import SymplecticTomography.Prefix

/-! Right-to-left assembly, and the two possible outcomes of the unnormalized step. -/

noncomputable section
open Matrix Set

namespace SymplecticTomography

variable {ι : Type} [Fintype ι] [LinearOrder ι] {A S T : Sq ι}
  {u v : Vec ι} {j : ι}

def headSet (j : ι) : Finset ι := Finset.univ.filter (· ≤ j)

@[simp] theorem mem_head {i j : ι} : i ∈ headSet j ↔ i ≤ j := by simp [headSet]

/-- All columns with larger indices have already fixed the tail. -/
theorem symmetric_assembly (ok : ι → Vec ι → Prop)
    (step : ∀ j (z : Vec ι), ∃ u : Vec ι, (∀ i, j < i → u i = z i) ∧ ok j u) :
    ∃ S : Sq ι, Sᵀ = S ∧ ∀ j, ok j (S.col j) := by
  suffices aux : ∀ s : Finset ι, ∃ S : Sq ι, Sᵀ = S ∧ ∀ j ∈ s, ok j (S.col j) by
    obtain ⟨M, hm, hk⟩ := aux Finset.univ
    exact ⟨M, hm, fun j => hk j (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · let j := s.min' he
      have hj := s.min'_mem he
      obtain ⟨M, hm, hk⟩ := ih _ (Finset.erase_ssubset hj)
      obtain ⟨x, hx, hxok⟩ := step j (M.col j)
      let N : Sq ι := Matrix.of fun a b => if b = j then x a else if a = j then x b else M a b
      have hsym (a b : ι) : M b a = M a b := congrArg (fun R : Sq ι => R a b) hm
      refine ⟨N, ?_, ?_⟩
      · ext a b
        by_cases ha : a = j <;> by_cases hb : b = j <;> simp [N, ha, hb, hsym a b]
      intro k hks
      by_cases hkj : k = j
      · subst k
        have hn : N.col j = x := by ext i; simp [N]
        rwa [hn]
      have hjk : j < k := lt_of_le_of_ne (Finset.min'_le s k hks) (Ne.symm hkj)
      have hn : N.col k = M.col k := by
        ext i
        by_cases hi : i = j
        · subst i
          simp [N, hkj, hx k hjk, hsym j k]
        · simp [N, hkj, hi]
      rw [hn]
      exact hk k (Finset.mem_erase.mpr ⟨hkj, hks⟩)
    · exact ⟨0, transpose_zero, fun j hj => False.elim (he ⟨j, hj⟩)⟩

theorem symmetric_agree (hS : Sᵀ = S) (hT : Tᵀ = T)
    (step : ∀ j, (∀ i, j < i → S i j = T i j) → S.col j = T.col j) : S = T := by
  classical
  let bad := Finset.univ.filter (fun i => S.col i ≠ T.col i)
  by_cases he : bad.Nonempty
  · let j := bad.max' he
    have hd : S.col j ≠ T.col j := (Finset.mem_filter.mp (bad.max'_mem he)).2
    exfalso
    apply hd
    apply step
    intro i hji
    have hi : S.col i = T.col i := by
      by_contra hne
      exact hji.not_ge (Finset.le_max' bad i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    exact (congrArg (fun R : Sq ι => R j i) hS).trans
      ((congrFun hi j).trans (congrArg (fun R : Sq ι => R j i) hT).symm)
  ext i j
  have heq : S.col j = T.col j := by
    by_contra hne
    exact he ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  exact congrFun heq i

omit [LinearOrder ι] in
theorem column_energy (hS : Sᵀ = S) (A : Sq ι) (j : ι) :
    (S * A * S) j j = pair A (S.col j) (S.col j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply']
  have h : S j = S.col j := funext fun i =>
    congrArg (fun R : Sq ι => R j i) hS.symm
  rw [h]
  rfl

theorem diagonal_formula (hS : Sᵀ = S) (A : Sq ι) (j : ι) :
    assemble A S (.inr j) (.inr j) = A⁻¹ j j + pair A (S.col j) (S.col j) := by
  change A⁻¹ j j + (S * A * S) j j = _
  rw [column_energy hS]

theorem mixed_entry (A S : Sq ι) (i j : ι) :
    assemble A S (.inl i) (.inr j) = (A *ᵥ S.col j) i := rfl

/-- The branch bit is the sign after orthogonal removal of the known tail. -/
def branch (A : Sq ι) (j : ι) (x : Vec ι) : Bool :=
  decide (0 ≤ liftVec A (headSet j) (A *ᵥ x) j)

theorem pair_on_last {x y : Vec ι}
    (hx : ∀ i, j < i → x i = 0) (hy : ∀ i, i < j → (A *ᵥ y) i = 0) :
    pair A x y = x j * (A *ᵥ y) j := by
  apply Finset.sum_eq_single j
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h | h
    · rw [hy i h, mul_zero]
    · rw [hx i h, zero_mul]
  · simp

theorem one_branch (hA : A.PosDef)
    (ht : ∀ i, j < i → u i = v i)
    (hr : ∀ i, i < j → (A *ᵥ u) i = (A *ᵥ v) i)
    (hq : pair A u u = pair A v v)
    (hb : branch A j u = branch A j v) : u = v := by
  let p := liftVec A (headSet j) (A *ᵥ u)
  let q := liftVec A (headSet j) (A *ᵥ v)
  have hout (i : ι) (hi : j < i) : p i = 0 ∧ q i = 0 := by
    have h : i ∉ headSet j := by simp [hi.not_ge]
    exact ⟨extend_off h _, extend_off h _⟩
  have hin (i : ι) (hi : i < j) : (A *ᵥ (p - q)) i = 0 := by
    have h : i ∈ headSet j := mem_head.mpr hi.le
    simp only [p, q, mulVec_sub, Pi.sub_apply, lift_read hA _ h, hr i hi, sub_self]
  have ht' : residual A (headSet j) u = residual A (headSet j) v :=
    residual_eq hA fun i hi => ht i (lt_of_not_ge (mt mem_head.mpr hi))
  have he : pair A p p = pair A q q := by
    rw [split_energy hA (headSet j) u, split_energy hA (headSet j) v, ht'] at hq
    exact add_left_cancel hq
  have hpq : p = q := by
    by_contra hn
    have hd := pair_pos hA (sub_ne_zero.mpr hn)
    have hd' := pair_on_last (A := A) (j := j) (x := p - q)
      (fun i hi => by simp [(hout i hi).1, (hout i hi).2]) hin
    rw [hd', Pi.sub_apply] at hd
    have hs := pair_on_last (A := A) (j := j) (x := p + q)
      (fun i hi => by simp [(hout i hi).1, (hout i hi).2]) hin
    rw [Pi.add_apply, pair_add_l, pair_sub_r, pair_sub_r, pair_comm (symmetric hA) q p, he] at hs
    have hz : (p j + q j) * (A *ᵥ (p - q)) j = 0 := by linarith
    have hne := (mul_ne_zero_iff.mp hd.ne')
    have hsum := (mul_eq_zero.mp hz).resolve_right hne.2
    have hsgn : 0 ≤ p j ↔ 0 ≤ q j := by simpa only [branch, decide_eq_decide] using hb
    rcases le_total 0 (p j) with h | h
    · exact hne.1 (by linarith [hsgn.mp h])
    · by_cases hq' : 0 ≤ q j
      · exact hne.1 (by linarith [hsgn.mpr hq'])
      · linarith
  change u - p = v - q at ht'
  rw [hpq] at ht'
  exact sub_left_inj.mp ht'

end SymplecticTomography

