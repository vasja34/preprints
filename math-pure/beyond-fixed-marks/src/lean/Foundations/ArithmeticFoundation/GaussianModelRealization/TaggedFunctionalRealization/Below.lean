-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.ShiftPreorder

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PreorderWithTopTheory
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_nonpos_below (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.mul_bound_in_proof_step_rank_integrals φ (0 : Matrix ρ Empty ℤ) Empty.elim (0 : Matrix Empty κ ℤ) l fun i => i.elim
  rwa [τ.value_eq_zero_aeval_iff_monotone (κ := Empty), Matrix.zero_mul] at h

theorem value_nonneg_mono_level (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.mul_bound_in_proof_step_rank_integrals φ v l (0 : Matrix κ Empty ℤ) Empty.elim fun _ i => i.elim
  rwa [τ.value_eq_zero_aeval_iff_monotone] at h

theorem submatrix_bound_below (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ) (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (Matrix.of fun i i' => if i = f i' then (1 : ℤ) else 0) = v.submatrix id f := by
    ext j i'
    simp [Matrix.mul_apply]
  rw [← e]
  refine τ.mul_bound_in_proof_step_rank_integrals φ v l _ l' fun i i' hq => ?_
  obtain rfl : i = f i' := by simpa using hq
  exact h i'

theorem submatrix_identity_below (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (submatrix_bound_below τ φ v f fun _ => le_rfl) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have h := submatrix_bound_below τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) g fun i => (congrArg l (hg i)).ge
  rwa [Matrix.submatrix_submatrix, hg.comp_eq_id, Function.id_comp, Matrix.submatrix_id_id] at h

def BelowInProof (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def belowUntopD (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if BelowInProof 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem l_identity_below {l : T} (h : BelowInProof 𝓛 l) (m : 𝓛) : belowUntopD 𝓛 l m = l := by
  rw [belowUntopD, ite_eq_left h, WithTop.untopD_coe]

theorem ite_eq_right_eq_below {s : WithTop T} (h : ¬ BelowInProof 𝓛 s) (m : 𝓛) : belowUntopD 𝓛 s m = m.1 := ite_eq_right h

theorem BelowInProof.s_eq_l {s : WithTop T} (h : BelowInProof 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨l, rfl, -⟩ := WithTop.le_coe_iff.1 hm
  exact ⟨l, rfl⟩

theorem exists_below_imp {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) : ∃ m', belowUntopD 𝓛 s m ≤ belowUntopD 𝓛 s' m' := by
  by_cases h' : BelowInProof 𝓛 s'
  · have hs : BelowInProof 𝓛 s := h'.imp fun _ => h.trans
    obtain ⟨l, rfl⟩ := hs.s_eq_l
    obtain ⟨l', rfl⟩ := h'.s_eq_l
    exact ⟨m, by rw [l_identity_below hs, l_identity_below h']; exact WithTop.coe_le_coe.1 h⟩
  by_cases hs : BelowInProof 𝓛 s
  · obtain ⟨l, rfl⟩ := hs.s_eq_l
    obtain ⟨m', hm'⟩ := id hs
    exact ⟨m', by rw [l_identity_below hs, ite_eq_right_eq_below h']; exact WithTop.coe_le_coe.1 hm'⟩
  · exact ⟨m, by rw [ite_eq_right_eq_below hs, ite_eq_right_eq_below h']⟩

def uNeFinrank (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => belowUntopD 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem rank_nonneg (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ uNeFinrank τ 𝓛 φ a t := value_nonneg_mono_level τ φ _ _

theorem matrix_eq_zero_tagged_functional_realization (a : κ → WithTop T) : uNeFinrank τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 :=
  le_antisymm (matrix_nonpos_below τ φ _) (rank_nonneg τ 𝓛 φ a 0)

theorem mul_bound_in_proof_tagged_functional_realization {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    uNeFinrank τ 𝓛 φ a (s * t) ≤ uNeFinrank τ 𝓛 φ a t :=
  τ.mul_bound_in_proof_aeval_iff_monotone φ s (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) _

theorem mul_bound_in_proof_below (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : uNeFinrank τ 𝓛 φ a (s * t) ≤ uNeFinrank τ 𝓛 φ b s := by
  classical
  have dom : ∀ k i (m : 𝓛), ∃ m', t k i ≠ 0 → belowUntopD 𝓛 (a i) m ≤ belowUntopD 𝓛 (b k) m' := fun k i m => by
    by_cases ht : t k i = 0
    · exact ⟨m, fun h' => absurd ht h'⟩
    · exact (exists_below_imp (h k i ht) m).imp fun _ h' _ => h'
  choose σ hσ using dom
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' => if p.2 = σ p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  have e : s.submatrix id (Prod.fst : κ × 𝓛 → κ) * q = (s * t).submatrix id Prod.fst := by
    ext j p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  rw [uNeFinrank, ← e]
  refine τ.mul_bound_in_proof_step_rank_integrals φ _ _ q _ fun p p' hq => ?_
  obtain ⟨h₁, h₂⟩ : p.2 = σ p.1 p'.1 p'.2 ∧ t p.1 p'.1 ≠ 0 := by simpa [q] using hq
  rw [h₁]
  exact hσ _ _ _ h₂

theorem submatrix_gt_below {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    uNeFinrank τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => belowUntopD 𝓛 (a p.1) p.2) fun p => belowUntopD 𝓛 (a' p.1) p.2) := by
  rw [uNeFinrank, ← submatrix_identity_below τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (j | j) (p | p) <;> rfl
  · ext (p | p) <;> rfl

def withTopInProof : PreorderMatrixRankBoundElimLamData ℤ (WithTop T) where
  rk _ a t := ⟨uNeFinrank τ 𝓛 φ a t, rank_nonneg τ 𝓛 φ a t⟩
  eRkIffIsAlgebraic _ a := NNReal.eq (matrix_eq_zero_tagged_functional_realization τ 𝓛 φ a)
  rankBoundPreorderMatrixRankBoundElimLamData _ b a s t _ h := ⟨mul_bound_in_proof_below τ 𝓛 φ b a s t h, mul_bound_in_proof_tagged_functional_realization τ 𝓛 φ a s t⟩
  hMapPreorderMatrixRankBoundElimLamData _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((submatrix_gt_below τ 𝓛 φ a a' t 0 t').trans (τ.matrix_eq_add_aeval_iff_monotone φ _ _ _ _)),
      (τ.add_le_matrix_aeval_iff_monotone φ _ _ _ _ _).trans (submatrix_gt_below τ 𝓛 φ a a' t w t').ge⟩

theorem coe_sort_submatrix_identity_gt (sumAssocInProof : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, BelowInProof 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    uNeFinrank τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have : Nonempty 𝓛 := sumAssocInProof.coe_sort
  rw [uNeFinrank, ← submatrix_identity_below τ φ v l (Prod.fst_surjective (β := 𝓛))]
  exact congrArg _ (funext fun p => l_identity_below (hl p.1) p.2)

end ArithmeticProofFramework.PreorderWithTopTheory
