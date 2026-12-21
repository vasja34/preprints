-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Length
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.AppIdentity
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PreorderBlockTheory

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : PreorderMatrixColTagData C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def mvPolynomialMatrixAttributeFromColsData (R : Type) (a : C) : MatrixAttributeFromColsData C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def mvPolynomialTaggedFunctionalRealization (C : Type) (b : R) : MatrixAttributeFromColsData C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem monotone_in_proof_matrix : Monotone (mvPolynomialMatrixAttributeFromColsData R : C → MatrixAttributeFromColsData C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c e => ?_, by simp, ?_, by simp [mvPolynomialMatrixAttributeFromColsData]⟩
  · obtain ⟨rfl, rfl⟩ : a' = c' ∧ a = c := by simpa [single_apply] using e
    exact h
  · ext c
    by_cases e : a = c <;> simp [mvPolynomialMatrixAttributeFromColsData, vecMul, dotProduct, single_apply, e, eq_comm (a := c)]

theorem monotone_mv_polynomial_matrix : Monotone (mvPolynomialTaggedFunctionalRealization C : R → MatrixAttributeFromColsData C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, c_bound_length, fun k' k e => ?_, vecMul_one _, ?_⟩
  · obtain ⟨rfl, rfl⟩ : b' = k' ∧ b = k := by simpa [single_apply] using e
    exact h
  · ext k c
    by_cases e : k = b' <;> simp [mvPolynomialTaggedFunctionalRealization, Matrix.mul_apply, single_apply, Matrix.one_apply, e, eq_comm]

theorem mv_polynomial_eq_zero_matrix (a : ι → C) : algebraMapIdentity r (mvPolynomialMatrixAttributeFromColsData R ∘ a) = 0 := by
  have : isIntegralToSubring (mvPolynomialMatrixAttributeFromColsData R ∘ a) = 0 := by
    ext x y
    simp [isIntegralToSubring, mvPolynomialMatrixAttributeFromColsData]
  rw [algebraMapIdentity, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def valuationLtOneMatrix : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (isIntegralToSubring (Sum.elim (mvPolynomialMatrixAttributeFromColsData R ∘ a) (mvPolynomialTaggedFunctionalRealization C ∘ b))) (matrixAckMembership (Sum.elim (mvPolynomialMatrixAttributeFromColsData R ∘ a) (mvPolynomialTaggedFunctionalRealization C ∘ b)) (fromCols t 1))
def matrixTaggedFunctionalRealization : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (isIntegralToSubring (mvPolynomialTaggedFunctionalRealization C ∘ b)) (matrixAckMembership (mvPolynomialTaggedFunctionalRealization C ∘ b) 1))

theorem elim_bound_matrix : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (valuationLtOneMatrix a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (matrixTaggedFunctionalRealization (C := C) b t) := by
  classical
  refine mul_le_max r
    (of fun x y => match x, y with
      | .inl (.inr k, s), .inl k' => if k = k' ∧ s = b k then -1 else 0
      | .inl (.inr k, s), .inr (.inr z) => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr z, .inr (.inr z') => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl i', c) => if i = i' ∧ c = a i then 1 else 0
      | .inr (k, c'), (.inl i, c) => if c' = c ∧ c = a i then t k i else 0
      | .inr z, (.inr k, c) => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨i | k, s⟩ | z) (k' | z' | z') h <;> simp at h ⊢
    · simp [h.1 ▸ h.2]
    · simp [h.1]
    · simp [h]
  · rintro (i | ⟨k, c'⟩) ⟨i' | k', c⟩ h <;> simp at h ⊢
    · exact h.2.le
    · exact h.1.ge
    · exact h.2.ge
  · ext (⟨i | k, s⟩ | ⟨k, s⟩) ⟨i' | k', c⟩ <;>
      simp [valuationLtOneMatrix, matrixTaggedFunctionalRealization, Matrix.mul_apply, isIntegralToSubring, matrixAckMembership, mvPolynomialMatrixAttributeFromColsData, mvPolynomialTaggedFunctionalRealization, Fintype.sum_prod_type, Matrix.one_apply, ite_and] <;>
      grind

theorem elim_matrix_matrix : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (matrixTaggedFunctionalRealization (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (valuationLtOneMatrix a b t) := by
  classical
  refine mul_le_max r
    (of fun x y => match x, y with
      | .inl k, .inl z => if z = (.inr k, b k) then -1 else 0
      | .inl k, .inr z => if z = (k, b k) then 1 else 0
      | .inr (.inl (k, s)), .inr z => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr (.inr z), .inr z' => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl i, c), .inl i' => if i = i' ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr k, c), .inr z => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, s⟩ | z) (z' | z') h <;> simp at h ⊢
    · simp [h]
    · simp [h]
    · simp [h.1]
    · simp [h]
  · rintro ⟨i | k, c⟩ (i' | z) h <;> simp at h ⊢
    · simp [h.2, h.1]
    · exact h.1.ge
    · simp [h]
  · ext (k | ⟨k, s⟩ | ⟨k, s⟩) (i' | ⟨k', c⟩) <;>
      simp [valuationLtOneMatrix, matrixTaggedFunctionalRealization, Matrix.mul_apply, isIntegralToSubring, matrixAckMembership, mvPolynomialMatrixAttributeFromColsData, mvPolynomialTaggedFunctionalRealization, Fintype.sum_prod_type, Matrix.one_apply, ite_and]
    grind

theorem elim_eq_mv_polynomial_matrix : lengthInProof r (Sum.elim (mvPolynomialMatrixAttributeFromColsData R ∘ a) (mvPolynomialTaggedFunctionalRealization C ∘ b)) (fromCols t 1) =
    r.N b a t + lengthInProof r (mvPolynomialTaggedFunctionalRealization C ∘ b) (1 : Matrix κ κ ℚ) := by
  have h : submoduleMembershipSumProductFormulas r (Sum.elim (mvPolynomialMatrixAttributeFromColsData R ∘ a) (mvPolynomialTaggedFunctionalRealization C ∘ b)) (fromCols t 1) =
      r.N b a t + submoduleMembershipSumProductFormulas r (mvPolynomialTaggedFunctionalRealization C ∘ b) (1 : Matrix κ κ ℚ) :=
    (le_antisymm (elim_bound_matrix r a b t) (elim_matrix_matrix r a b t)).trans (r.block _ _ _ _ _ _ 0).1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, submodule_membership_identity, h, elim_eq_add_length, mv_polynomial_eq_zero_matrix, zero_add]
  ring
end split

theorem hcols_matrix_matrix : Nonempty (PreorderSubMonotoneTagData r) := by
  classical
  obtain ⟨M, U, hU, -, hlg⟩ := (rankBoundElimIdentity r).surjective_eq_rel
  have hcols : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ),
      FiniteMassSubmoduleSystem.rank (M := M) (det_ne_zero_trunc_comap_eq t (U ∘ τ)) = lengthInProof r τ t := fun τ t => by
    rw [det_ne_zero_trunc_comap_eq, Finset.sup_univ_eq_iSup]
    exact hlg τ t
  refine ⟨⟨M.toCompleteMeasuredSubmoduleSystem, U ∘ mvPolynomialMatrixAttributeFromColsData R, U ∘ mvPolynomialTaggedFunctionalRealization C, hU.comp monotone_in_proof_matrix, hU.comp monotone_mv_polynomial_matrix, fun a b p q => ?_⟩⟩
  rw [← Matrix.one_mul p, ← comap_submodule_eq_mul, ← matrix_identity_preorder_block_theory, ← M.rel_map, mul_identity_comap_submodule_eq_direct_sum, Matrix.one_mul,
    ← ENNReal.toReal_eq_toReal_iff' (FiniteMassSubmoduleSystem.rel_distinct _ _) ENNReal.coe_ne_top, FiniteMassSubmoduleSystem.rel_eq_sub le_sup_right,
    ← matrix_identity_function, Function.comp_assoc, Function.comp_assoc, ← Sum.comp_elim, hcols, hcols, elim_eq_mv_polynomial_matrix]
  simp

end ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
