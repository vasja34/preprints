-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Reindex
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.TagInfLe

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure TagMatrixIccData (r : CardMonoCondition E E) : Prop where
  matrixTagMatrixIccData : r.LocSubmoduleConditionScalarSubmoduleMaps
  tagMatrix : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix κ (Option ι) ℚ)
    (ξ finiteIndexInProof : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • finiteIndexInProof, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) * (r.N b (fun o => o.elim ⟨finiteIndexInProof, β'⟩ a) m : ℝ) ^ θ
  tagMatrixTagMatrixIccData : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) * (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.ackMembership ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

namespace TagMatrixIccData
variable {r : CardMonoCondition E E} (h : TagMatrixIccData r) (ρ : PreorderSubMonotoneTagData r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem matrix_general_linear_group : TagMatrixIccData r.matrixGeneralLinearGroup where
  matrixTagMatrixIccData := h.matrixTagMatrixIccData.matrix_general_linear_group
  tagMatrix b a m ξ finiteIndexInProof β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.existsCharZeroIsAlgClosed ∘ fun o => o.elim t a) = fun o : Option _ => o.elim t.existsCharZeroIsAlgClosed (Tag.existsCharZeroIsAlgClosed ∘ a) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.tagMatrixTagMatrixIccData (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose ξ finiteIndexInProof (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [PreorderMatrixColTagData.tag_identity, e]
    exact this
  tagMatrixTagMatrixIccData b a m ξ finiteIndexInProof β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.existsCharZeroIsAlgClosed ∘ fun o => o.elim t b) = fun o : Option _ => o.elim t.existsCharZeroIsAlgClosed (Tag.existsCharZeroIsAlgClosed ∘ b) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.tagMatrix (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose ξ finiteIndexInProof (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [PreorderMatrixColTagData.tag_identity, e]
    exact this
  pair ξ ζ := by
    rw [norm_sub_rev, ← h.pair, PreorderMatrixColTagData.ackMembership, PreorderMatrixColTagData.tag_identity, Matrix.transpose_one]
    simp only [PreorderMatrixColTagData.ackMembership, Function.comp_def, Tag.existsCharZeroIsAlgClosed, neg_zero]

theorem ack_membership_eq_exp (ξ ζ : E) (c d : ℝ) : r.ackMembership ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have hc := h.matrixTagMatrixIccData.col (fun _ : Unit => (⟨ζ, d⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 c
  have hr := h.matrixTagMatrixIccData.row (fun _ : Unit => (⟨ζ, 0⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [PreorderMatrixColTagData.ackMembership, hc, hr, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← h.pair, mul_assoc]
  rfl

theorem add_le_low (ξ finiteIndexInProof : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • finiteIndexInProof, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨finiteIndexInProof, c'⟩ ⊔ ρ.low b := by
  let a : Fin 2 → Tag E := ![⟨ξ, c⟩, ⟨finiteIndexInProof, c'⟩]
  have hN : r.matrixConvexHullPerimeters b (fun o : Option (Fin 2) => o.elim _ a) ≤
      r.matrixConvexHullPerimeters b (fun o : Option (Fin 2) => o.elim (a 0) a) ^ (1 - θ) *
        r.matrixConvexHullPerimeters b (fun o : Option (Fin 2) => o.elim (a 1) a) ^ θ := h.tagMatrix b a (fun _ _ => 1) ξ finiteIndexInProof c c' θ hθ
  rw [IsModularLatticeSupLeSupRightTheory.matrix_identity_tag_inf_le ρ, IsModularLatticeSupLeSupRightTheory.matrix_identity_tag_inf_le ρ, ← Real.rpow_add' (IsModularLatticeSupLeSupRightTheory.matrix_nonneg_tag_inf_le r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.rel_eq_enn_real_high, ← ρ.rel_eq_enn_real_high, IsModularLatticeSupLeSupRightTheory.elim_identity_tag_inf_le] at hrel
  rw [← IsModularLatticeSupLeSupRightTheory.tag_eq_tag_inf_le]
  exact (IsModularLatticeSupLeSupRightTheory.subTagInfLe ρ.M).a_bound_split hrel ((ρ.rel_eq_enn_real_high _ _).trans_ne ENNReal.ofReal_ne_top)

theorem add_bound_tag_matrix_icc_data (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤ ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  let b : Fin 2 → Tag E := ![⟨ζ, d⟩, ⟨ζ', d'⟩]
  have hN : r.matrixConvexHullPerimeters (fun o : Option (Fin 2) => o.elim _ b) a ≤
      r.matrixConvexHullPerimeters (fun o : Option (Fin 2) => o.elim (b 0) b) a ^ (1 - θ) *
        r.matrixConvexHullPerimeters (fun o : Option (Fin 2) => o.elim (b 1) b) a ^ θ := h.tagMatrixTagMatrixIccData b a (fun _ _ => 1) ζ ζ' d d' θ hθ
  rw [IsModularLatticeSupLeSupRightTheory.matrix_identity_is_modular_lattice_sup_le_sup_right_theory ρ, IsModularLatticeSupLeSupRightTheory.matrix_identity_is_modular_lattice_sup_le_sup_right_theory ρ, ← Real.rpow_add' (IsModularLatticeSupLeSupRightTheory.matrix_nonneg_tag_inf_le r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.rel_eq_enn_real_high, ← ρ.rel_eq_enn_real_high, IsModularLatticeSupLeSupRightTheory.low_identity_tagged_functional_realization] at hrel
  rw [← IsModularLatticeSupLeSupRightTheory.low_identity_tag_inf_le]
  exact (IsModularLatticeSupLeSupRightTheory.subTagInfLe ρ.M).eval_identity_split.a_bound_split (A := OrderDual.toDual _) (B := OrderDual.toDual (ρ.low b))
    (C := OrderDual.toDual (ρ.high a)) hrel ((ρ.rel_eq_enn_real_high a b).trans_ne ENNReal.ofReal_ne_top)

private def subTagMatrixIccData : IsModularLatticeSupLeSupRightTheory.NormedAddCommGroupInnerProductDataNumberFieldLogHeight E (ρ.Sub Unit) where
  __ := IsModularLatticeSupLeSupRightTheory.subTagInfLe ρ.M
  U := ρ.U
  K := ρ.K
  monotoneSymm := ρ.monotoneSymm
  monotoneMvPolynomialIdentity := ρ.monotoneMvPolynomialIdentity
  pair ξ ζ c d := (ρ.rel_eq_enn_real_reindex _ _).trans (by rw [h.ack_membership_eq_exp])
  add_le_low ξ finiteIndexInProof c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.add_le_low ρ ξ finiteIndexInProof c c' hθ b
  add_bound_tag_matrix_icc_data ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.add_bound_tag_matrix_icc_data ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := IsModularLatticeSupLeSupRightTheory.rel_eq_of_real h.matrixTagMatrixIccData ρ c (fun _ : Unit => u) b
    simp only [PreorderSubMonotoneTagData.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    IsModularLatticeSupLeSupRightTheory.rel_identity_tag_inf_le (IsModularLatticeSupLeSupRightTheory.pull_eq_mul_tag_inf_le h.matrixTagMatrixIccData c) ρ (ρ.pull (IsModularLatticeSupLeSupRightTheory.tagTagInfLe E c) (IsModularLatticeSupLeSupRightTheory.tagTagInfLe E c)) u₀ u₁ u k b i hi

private def subTaggedFunctionalRealization : IsModularLatticeSupLeSupRightTheory.NormedAddCommGroupInnerProductDataNumberFieldLogHeight E (ρ.Sub Unit)ᵒᵈ where
  __ := (IsModularLatticeSupLeSupRightTheory.subTagInfLe ρ.M).eval_identity_split
  U t := OrderDual.toDual (ρ.K t.existsCharZeroIsAlgClosed)
  K t := OrderDual.toDual (ρ.U t.existsCharZeroIsAlgClosed)
  monotoneSymm _ _ h := ρ.monotoneMvPolynomialIdentity ⟨h.1.symm, neg_le_neg h.2⟩
  monotoneMvPolynomialIdentity _ _ h := ρ.monotoneSymm ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.rel_eq_enn_real_reindex _ _).trans (by rw [Tag.existsCharZeroIsAlgClosed, Tag.existsCharZeroIsAlgClosed, h.ack_membership_eq_exp, norm_sub_rev]; congr 2; ring)
  add_le_low ξ finiteIndexInProof c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.add_bound_tag_matrix_icc_data ρ ξ finiteIndexInProof (-c) (-c') hθ (Tag.existsCharZeroIsAlgClosed ∘ b)).trans (ρ.monotoneMvPolynomialIdentity ⟨rfl, by simp only [Tag.existsCharZeroIsAlgClosed]; linarith⟩)
  add_bound_tag_matrix_icc_data ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.add_le_low ρ ζ ζ' (-d) (-d') hθ (Tag.existsCharZeroIsAlgClosed ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := IsModularLatticeSupLeSupRightTheory.rel_eq_of_real_tag_inf_le h.matrixTagMatrixIccData ρ (-c) (Tag.existsCharZeroIsAlgClosed ∘ b) (fun _ : Unit => u.existsCharZeroIsAlgClosed)
    simp only [PreorderSubMonotoneTagData.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg, ← IsModularLatticeSupLeSupRightTheory.tag_neg_add_eq] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := IsModularLatticeSupLeSupRightTheory.rel_identity_tag_inf_le_tagged_functional_realization (IsModularLatticeSupLeSupRightTheory.pull_eq_mul_tag_inf_le h.matrixTagMatrixIccData (-c)) ρ (ρ.pull (IsModularLatticeSupLeSupRightTheory.tagTagInfLe E (-c)) (IsModularLatticeSupLeSupRightTheory.tagTagInfLe E (-c)))
      u₀.existsCharZeroIsAlgClosed u₁.existsCharZeroIsAlgClosed u.existsCharZeroIsAlgClosed k.existsCharZeroIsAlgClosed (Tag.existsCharZeroIsAlgClosed ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, IsModularLatticeSupLeSupRightTheory.tag_neg_add_eq]
    exact this

theorem tendsto_gt_rel_tag_matrix_icc_data (ξ finiteIndexInProof : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨finiteIndexInProof, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨finiteIndexInProof, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • finiteIndexInProof, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (h.subTagMatrixIccData ρ).tendsto_gt_rel_tagged_functional_realization ξ finiteIndexInProof c c' hθ ⟨_, _, b, rfl⟩

theorem low_bound_tag_matrix_icc_data (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (h.subTagMatrixIccData ρ).split ξ e c β ⟨_, _, b, rfl⟩

theorem add_bound_tagged_functional_realization (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤ ρ.K ⟨ζ, d⟩ := by
  have hS : IsModularLatticeSupLeSupRightTheory.NumberFieldLogHeightConditionNumberFieldLogHeight (h.subTaggedFunctionalRealization ρ).K (OrderDual.toDual (ρ.high a)) :=
    ⟨_, _, Tag.existsCharZeroIsAlgClosed ∘ a, congrArg (fun a => OrderDual.toDual (ρ.high a)) (funext fun i => Tag.ext rfl (neg_neg _).symm)⟩
  have key : (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ + e, -(-d - -β)⟩ ⊓ ρ.high a) ⊓
      (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ - e, -(-d + -β)⟩ ⊓ ρ.high a) ≤ ρ.K ⟨ζ, - -d⟩ :=
    (h.subTaggedFunctionalRealization ρ).split ζ e (-d) (-β) hS
  rw [neg_neg, (by ring : -(-d - -β) = d - β), (by ring : -(-d + -β) = d + β)] at key
  rw [sup_comm (_ ⊓ ρ.K ⟨ζ + e, d - β⟩), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_rfl (le_trans (le_inf ?_ ?_) key)
  · exact inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le)
  · rw [sup_comm (ρ.K ⟨ζ, d⟩ ⊓ _), inf_comm (ρ.K ⟨ζ - e, d + β⟩), ← sup_inf_assoc_of_le _ inf_le_left]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)

end TagMatrixIccData
end ArithmeticProofFramework.FlatRealization
