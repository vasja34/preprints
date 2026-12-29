module

public import CommonBounds.HiddenChord

/-! # Lower bounds with arbitrary deterministic postprocessing -/

@[expose] public section
noncomputable section
namespace CommonBounds

/-- A fixed budget decision tree. Padding a short branch by ignored requests is allowed. -/
inductive Inquiry : ℕ → Type where
  | answer (D : Sheet) : Inquiry 0
  | ask {m : ℕ} (t : ℝ) (ok : UnitPt t) (next : ℝ → Inquiry m) : Inquiry (m+1)

variable {m : ℕ} {q r : ℝ → ℝ} {ε d : ℝ} {D : Sheet}

def Inquiry.result : {n : ℕ} → Inquiry n → (ℝ → ℝ) → Sheet
  | _, .answer d, _ => d
  | _, .ask t _ next, v => (next (v t)).result v

def Inquiry.cuts : {n : ℕ} → Inquiry n → (ℝ → ℝ) → Fin n → ℝ
  | _, .answer _, _ => Fin.elim0
  | _, .ask t _ next, v => Fin.cons t ((next (v t)).cuts v)

theorem Inquiry.legal (p : Inquiry m) (v : ℝ → ℝ) (i : Fin m) : UnitPt (p.cuts v i) := by
  induction p with
  | answer => exact Fin.elim0 i
  | ask t ok _ h =>
    cases i using Fin.cases with
    | zero => exact ok
    | succ j => exact h (v t) j

theorem Inquiry.identical (p : Inquiry m) (v w : ℝ → ℝ)
    (eq : ∀ i, w (p.cuts v i) = v (p.cuts v i)) : p.result w = p.result v := by
  induction p with
  | answer => rfl
  | ask t ok next h =>
    have a : w t = v t := eq 0
    rw [Inquiry.result,Inquiry.result,a]
    exact h (v t) (fun i => eq i.succ)

def Miss (q : ℝ → ℝ) (D : Sheet) (e : ℝ) : Prop :=
  ∃ x y, UnitPt x ∧ UnitPt y ∧ e ≤ |D x y-commonBound q x y|

theorem Separated.miss (v : Separated q r d) (D : Sheet) : Miss q D (d/2) ∨ Miss r D (d/2) := by
  obtain ⟨x,y,i,j,b⟩ := v
  rcases le_total (d/2) (D x y-commonBound q x y) with z|z
  · exact Or.inl ⟨_,_,i,j,z.trans (le_abs_self _)⟩
  · exact Or.inr ⟨_,_,i,j,le_trans (by linarith) (neg_le_abs _)⟩

theorem Ambiguous.middle {t : ℝ} (z : Ambiguous q r ε t) :
    |(inputDiagonal q t+inputDiagonal r t)/2-inputDiagonal q t| ≤ ε ∧
    |(inputDiagonal q t+inputDiagonal r t)/2-inputDiagonal r t| ≤ ε := by
  unfold Ambiguous at z
  rw [abs_le] at z
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem fixed_lower (s : Fin m → ℝ) (post : (Fin m → ℝ) → Sheet)
    (e : 0 ≤ ε) (u : ε ≤ 1/8) :
    ∃ q v, Tent q ∧ (∀ i, |v i-inputDiagonal q (s i)| ≤ ε) ∧
      Miss q (post v) (44/137*(2*ε+7/(240*(m+1:ℝ)))/2) := by
  obtain ⟨q,r,g,h,w,b⟩ := peak_pair s e u
  let v := fun i => (inputDiagonal q (s i)+inputDiagonal r (s i))/2
  rcases b.miss (post v) with a|a
  · exact ⟨_,_,g,fun i => (w i).middle.1,a⟩
  · exact ⟨_,_,h,fun i => (w i).middle.2,a⟩

theorem sequential_lower (p : Inquiry m) (e : 0 ≤ ε) (u : ε ≤ 1/8) :
    ∃ q v, Tent q ∧ (∀ ⦃t⦄, UnitPt t → |v t-inputDiagonal q t| ≤ ε) ∧
      Miss q (p.result v) (max (1/(60*(m+1:ℝ)^2)) (4*ε/5)/2) := by
  rcases le_total (1/(60*(m+1:ℝ)^2)) (4*ε/5) with l|l
  · rw [max_eq_right l]
    obtain ⟨q,g,w,b⟩ := noise_pair e u
    let v := fun t => (inputDiagonal arcGap t+inputDiagonal q t)/2
    rcases b.miss (p.result v) with a|a
    · exact ⟨_,_,arc_tent,fun _ i => (w i).middle.1,a⟩
    · exact ⟨_,_,g,fun _ i => (w i).middle.2,a⟩
  · rw [max_eq_left l]
    obtain ⟨q,g,w,b⟩ := arc_pair (p.cuts (inputDiagonal arcGap)) (p.legal _)
    have eq := p.identical _ _ w
    rcases b.miss (p.result (inputDiagonal arcGap)) with a|a
    · exact ⟨_,_,arc_tent,fun _ _ => by simpa using e,a⟩
    · rw [← eq] at a
      exact ⟨_,_,g,fun _ _ => by simpa using e,a⟩

end CommonBounds
