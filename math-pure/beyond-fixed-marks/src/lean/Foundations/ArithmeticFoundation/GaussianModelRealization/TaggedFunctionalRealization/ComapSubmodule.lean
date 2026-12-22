-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.ComapSubmoduleEqDirectSum

@[expose] public section

open Finset Matrix
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {C R : Type} [Preorder C] [Preorder R] {r r' : PreorderMatrixColTagData C R}
  {ι κ κ' μ ν ν' infinitePlaceInProof : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype infinitePlaceInProof]

section one
variable (ρ : PreorderSubMonotoneTagData r)

theorem rel_eq_enn_real_high (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = r.N b a fun _ _ => 1 := by
  rw [PreorderSubMonotoneTagData.high, PreorderSubMonotoneTagData.low, ← matrix_eq_univ, ← matrix_eq_univ_comap_submodule_eq_direct_sum, ρ.rel_eq]
  congr 2
  ext k i
  simp [Matrix.mul_apply]

theorem rel_eq_enn_real_reindex (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = r.N (fun _ : Unit => b) (fun _ : Unit => a) 1 := by
  have h := rel_eq_enn_real_high ρ (fun _ : Unit => a) fun _ : Unit => b
  have one : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
  simpa [PreorderSubMonotoneTagData.high, PreorderSubMonotoneTagData.low, one] using h

theorem rel_identity_comap_submodule_tagged_functional_realization {M : MeasuredSubmoduleSystem.{0} ℚ} (X P P' : M.toSubmoduleSystem.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P + M.rel (X ⊓ P) P' := by
  rw [← M.rel_inf, ← inf_assoc, M.rel_add (inf_le_left : X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.rel_inf, M.rel_inf]

theorem rel_eq_elim (a : ι → C) (b : κ → R) (b' : κ' → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (p' : Matrix κ' ν ℚ) :
    r.N b a (p * q) + ρ.M.rel (det_ne_zero_trunc_comap_eq q (ρ.U ∘ a) ⊓ mvPolynomialIffEval p (ρ.K ∘ b)) (mvPolynomialIffEval p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p' * q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, matrix_identity_comap_submodule_eq_direct_sum, rel_identity_comap_submodule_tagged_functional_realization]

theorem low_comap_submodule (b₀ : infinitePlaceInProof → R) (m : Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).comap m = mvPolynomialIffEval (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd : μ × infinitePlaceInProof → infinitePlaceInProof)) :=
  univ_inf m _
end one

variable (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') (b₀ : infinitePlaceInProof → R)

inductive SubMatrixRelEqCases : ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → C) (b : κ → R) (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) :
      SubMatrixRelEqCases (det_ne_zero_trunc_comap_eq q (ρ.U ∘ a) ⊓ mvPolynomialIffEval p (ρ.K ∘ b)) (det_ne_zero_trunc_comap_eq q (ρ'.U ∘ a) ⊓ mvPolynomialIffEval p (ρ'.K ∘ b))

inductive SubMatrixLowRelEqCases : ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν : Type} [Fintype ν] {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : SubMatrixRelEqCases ρ ρ' X X') (m : Matrix μ ν ℚ) :
      SubMatrixLowRelEqCases (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)

variable {ρ ρ' b₀}

theorem SubMatrixRelEqCases.specialize_direct_sum {X : ρ.Sub ν} {X' : ρ'.Sub ν} {Y : ρ.Sub ν'} {Y' : ρ'.Sub ν'} (h : SubMatrixRelEqCases ρ ρ' X X')
    (h' : SubMatrixRelEqCases ρ ρ' Y Y') : SubMatrixRelEqCases ρ ρ' (X.directSum Y) (X'.directSum Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, from_blocks_eq_direct_sum_submodules, from_blocks_eq_direct_sum_submodules_comap_submodule_eq_direct_sum, direct_sum_submodules_identity_order_on_submodules] using
    SubMatrixRelEqCases.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')

theorem SubMatrixRelEqCases.comp_elim_inf_assoc {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : SubMatrixRelEqCases ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    SubMatrixRelEqCases ρ ρ' (X ⊓ mvPolynomialIffEval p' (ρ.K ∘ b')) (X' ⊓ mvPolynomialIffEval p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, matrix_identity_comap_submodule_eq_direct_sum, inf_assoc] using
    SubMatrixRelEqCases.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')

namespace SubMatrixLowRelEqCases
variable {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}

theorem submodule_eq_top (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A') (hB : SubMatrixLowRelEqCases ρ ρ' b₀ B B') : SubMatrixLowRelEqCases ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [direct_sum_submodules_identity, ← sup_sup_distrib_right] using SubMatrixLowRelEqCases.mk (b₀ := b₀) (h.specialize_direct_sum h') (fromCols m m')

theorem map (t : Matrix κ ι ℚ) (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A') :
    SubMatrixLowRelEqCases ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.sub_direct_sum_submodules, Sub.h_identity, sup_assoc, sup_eq_right.2 (arithmetic_action_sum_mem_le t _)] using
    SubMatrixLowRelEqCases.mk (b₀ := b₀) h (t * m)

theorem comap_submodule (t : Matrix κ ι ℚ) {B : ρ.Sub κ} {B' : ρ'.Sub κ} (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A')
    (hB : SubMatrixLowRelEqCases ρ ρ' b₀ B B') : SubMatrixLowRelEqCases ρ ρ' b₀ (A ⊓ B.comap t) (A' ⊓ B'.comap t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [comap_submodule_eq_direct_sum, comap_submodule_eq_direct_sum, low_comap_submodule, low_comap_submodule]
  exact .mk ((h.specialize_direct_sum h').comp_elim_inf_assoc _ _) _

theorem degree_of_le_n (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A') (hB : SubMatrixLowRelEqCases ρ ρ' b₀ B B') : SubMatrixLowRelEqCases ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [comap_one] using hA.comap_submodule 1 hB

theorem low_bound (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A') : (ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  obtain ⟨h, m⟩ := hA
  exact ⟨le_sup_right, le_sup_right⟩
end SubMatrixLowRelEqCases

theorem SubMatrixRelEqCases.rel_distinct {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : SubMatrixRelEqCases ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ.M.rel X (mvPolynomialIffEval p' (ρ.K ∘ b')) ≠ ∞ := by
  obtain ⟨a, b, q, p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (rel_eq_elim ρ a b b' q p p').le)

theorem SubMatrixLowRelEqCases.rel_distinct {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : SubMatrixLowRelEqCases ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, low_comap_submodule]
  exact h.rel_distinct _ _

variable {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = c * r.N b a m)
include hN

theorem SubMatrixRelEqCases.ideal_identity_reindex {X : ρ.Sub ν} {X' : ρ'.Sub ν} (h : SubMatrixRelEqCases ρ ρ' X X') (b' : κ → R) (p' : Matrix κ ν ℚ) :
    ρ'.M.rel X' (mvPolynomialIffEval p' (ρ'.K ∘ b')) = c * ρ.M.rel X (mvPolynomialIffEval p' (ρ.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p * q)))).1 ?_
  rw [rel_eq_elim, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, rel_eq_elim]

theorem SubMatrixLowRelEqCases.rel_identity_sub_matrix_low_rel_eq_cases {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : SubMatrixLowRelEqCases ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c * ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, low_comap_submodule, low_comap_submodule]
  exact h.ideal_identity_reindex hN _ _

theorem SubMatrixLowRelEqCases.ideal_identity_reindex {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι} (hA : SubMatrixLowRelEqCases ρ ρ' b₀ A A') (hB : SubMatrixLowRelEqCases ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have h := (hA.submodule_eq_top hB).rel_identity_sub_matrix_low_rel_eq_cases hN
  rw [ρ.M.rel_add hB.low_bound.1 le_sup_right, ρ'.M.rel_add hB.low_bound.2 le_sup_right, hB.rel_identity_sub_matrix_low_rel_eq_cases hN, mul_add,
    ρ.M.rel_identity, ρ'.M.rel_identity] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.rel_distinct)).1 h

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
