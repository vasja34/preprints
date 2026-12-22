-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.CardLeSubmodule
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.IocEvalIffCondition
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.AddIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.KroneckerMapTagTheory

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {r r' : CardMonoCondition C R}

theorem tendsto_nhds_unique_eq_pair_mem_dom_upper_data [𝒰.NeBot] (h : TagMatrixConditionKroneckerTrace F 𝒰 s u t r) (h' : TagMatrixConditionKroneckerTrace F 𝒰 s u t r') {ι κ : Type} [Fintype ι]
    [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) : (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem h_unique [𝒰.NeBot] (h : TagMatrixConditionKroneckerTrace F 𝒰 s u t r) (h' : TagMatrixConditionKroneckerTrace F 𝒰 s u t r') (h'' : TagMatrixConditionKroneckerTrace F 𝒰 s' u t r') :
    TagMatrixConditionKroneckerTrace F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [tendsto_nhds_unique_eq_pair_mem_dom_upper_data h h']
  exact h'' b a m
end unique

attribute [local irreducible] TagMatrixConditionKroneckerTrace

structure PairMemDomUpperData (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)) (c₀ : C) (r : CardMonoCondition C Unit) : Prop where
  nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)
  idealMembership : IdealMembershipCondition (𝒱 : Filter S) u
  mvPolynomialLeCard : IocEvalIffCondition F (𝒱 : Filter S) u fun (_ : Unit) σ => MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 σ)
  plain : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).MvPolynomialLenData
  hElimDistinctIdentity : TagMatrixConditionKroneckerTrace F (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) 1 (injectiveEqAlgebraMap u)
    (fun _ z => MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 z.2)) r

section topIdentity
variable {A B : Type} [Fintype A] [Fintype B]

theorem ideal_membership_eq_zero : (MvPolynomialMatrix.sub_polynomial_matrix_congruence A).idealMembership = 0 := by simp [MvPolynomialMatrix.idealMembership, MvPolynomialMatrix.sub_polynomial_matrix_congruence]

theorem eval_iff_planar_tensor_families {e : MvPolynomialMatrix A} (h : e.MvPolynomialLenData) {t : ℝ} (ht : 0 ≤ t) : (e.evalIff t).MvPolynomialLenData :=
  ⟨(h.1.eval_iff ht).trans (MvPolynomialMatrix.eval_iff_planar_tensor_families t).1, (MvPolynomialMatrix.eval_iff_planar_tensor_families t).2.trans (h.2.eval_iff ht)⟩

theorem inl_inr_comap_submodule {e : MvPolynomialMatrix A} {e' : MvPolynomialMatrix B} (h : e.MvPolynomialLenData) (h' : e'.MvPolynomialLenData) : (e.mul e').MvPolynomialLenData :=
  ⟨(h.1.mul h'.1).trans MvPolynomialMatrix.inl_inr_comap_submodule.1, MvPolynomialMatrix.inl_inr_comap_submodule.2.trans (h.2.mul h'.2)⟩

theorem one_identity_pair_mem_dom_upper_data (F : Flat) [Nonempty A] {e : MvPolynomialMatrix A} (h : e.MvPolynomialLenData) :
    (evalEqZero 1 (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) e).ex F 1 = 1 :=
  (le_antisymm ((matrix_in_proof_comap_submodule (.refl_impl _) h.1).sum_le_card F one_pos) ((matrix_in_proof_comap_submodule (.refl_impl _) h.2).sum_le_card F one_pos)).trans
    (one_identity_comap_submodule F zero_le_one 1)
end topIdentity

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {c₀ : C} {r : CardMonoCondition C Unit}

theorem exists_tag_matrix (hF : F.IsPositivelyHomogeneous) (hu : IdealMembershipCondition (𝒱 : Filter S) u)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u fun (_ : Unit) σ => MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 σ)) : ∃ r : CardMonoCondition C Unit, r.LocSubmoduleConditionScalarSubmoduleMaps ∧
      ∀ s > (0 : ℝ), TagMatrixConditionKroneckerTrace F (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) s (injectiveEqAlgebraMap u)
        (fun _ z => MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := exists_elim_distinct_filter hF hu (fun _ => ⟨0, Eventually.of_forall fun _ => ideal_membership_eq_zero.le⟩) hb
  exact ⟨r, hr, fun s hs => TagMatrixConditionKroneckerTrace.congr F hs (h s hs) (fun _ => Eventually.of_forall fun _ => ⟨.refl_impl _, .refl_impl _⟩)
    fun _ => Eventually.of_forall fun _ => MvPolynomialMatrix.eval_iff_planar_tensor_families _⟩

namespace PairMemDomUpperData
variable (hF : F.IsPositivelyHomogeneous) (W : PairMemDomUpperData F 𝒱 u c₀ r)
include W

include hF in
theorem elim_distinct_filter_is_homogeneous_eq_matrix {s : ℝ} (hs : 0 < s) : TagMatrixConditionKroneckerTrace F (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) s
    (injectiveEqAlgebraMap u) (fun _ z => MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 z.2)) r := by
  obtain ⟨r', -, h⟩ := exists_tag_matrix hF W.idealMembership W.mvPolynomialLeCard
  exact h_unique W.hElimDistinctIdentity (h 1 one_pos) (h s hs)

include hF in
theorem exp_identity_pair_mem_dom_upper_data {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', matrixTagMatrixIccData, h⟩ := exists_tag_matrix hF W.idealMembership W.mvPolynomialLeCard
  rw [tendsto_nhds_unique_eq_pair_mem_dom_upper_data W.hElimDistinctIdentity (h 1 one_pos), tendsto_nhds_unique_eq_pair_mem_dom_upper_data W.hElimDistinctIdentity (h 1 one_pos), ← matrixTagMatrixIccData.col]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem elim_distinct_filter_pair_mem_dom_upper_data : ∀ᶠ z in (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  filter_iff_ultrafilter_rec.2 (Eventually.of_forall fun _ => W.nonempty)

theorem elim_distinct_filter_planar_tensor_families : ∀ᶠ z in (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)), (injectiveEqAlgebraMap u c₀ z).MvPolynomialLenData :=
  filter_iff_ultrafilter_rec.2 (Eventually.of_forall fun _ => W.plain.mono fun _ h => eval_iff_planar_tensor_families h (by positivity))

theorem ack_membership_eq_exp : r.ackMembership ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (W.hElimDistinctIdentity.ack_membership F c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.elim_distinct_filter_planar_tensor_families, W.elim_distinct_filter_pair_mem_dom_upper_data] with z hz hA
  exact (one_identity_pair_mem_dom_upper_data F hz).symm

include hF in
theorem card_le_mul_pair_mem_dom_upper_data {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have frob := card_le_submodule F W.elim_distinct_filter_pair_mem_dom_upper_data W.idealMembership.arithmetic_effective_form_ioc_eval_iff_condition W.elim_distinct_filter_planar_tensor_families h0 h1 (W.elim_distinct_filter_is_homogeneous_eq_matrix hF h0)
    W.hElimDistinctIdentity a v
  have hD : (0 : ℝ) ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      r.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := r.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun hNeInProof => hi (Matrix.one_apply_ne hNeInProof)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  have mean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) hD (sub_add_cancel 1 l)
  rw [div_one] at frob
  linarith

include hF in
theorem tag_eq_mul : ∃ r₂ : CardMonoCondition (C × C) Unit,
    PairMemDomUpperData F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have idealMembership : IdealMembershipCondition (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.idealMembership c.1
    obtain ⟨B', hB'⟩ := W.idealMembership c.2
    exact ⟨max B B', (hB.and hB').mono fun σ h => (MvPolynomialMatrix.max_identity_comap_submodule ..).trans_le (max_le_max h.1 h.2)⟩
  have mvPolynomialLeCard : IocEvalIffCondition F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.mvPolynomialLeCard c.1 ()
    obtain ⟨B', hB'⟩ := W.mvPolynomialLeCard c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    refine le_trans ?_ (mul_le_mul h.1 h.2 (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..) ((KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..).trans h.1))
    rw [← mul_identity_planar_tensor_families, TagTransposeTransposeTheory.eval_iff_identity_add_identity]
    exact (matrix_in_proof_comap_submodule ((MvPolynomialMatrix.eval_iff_planar_tensor_families η).1.trans (inl_inr_comap_submodule (MvPolynomialMatrix.eval_iff_planar_tensor_families η) (MvPolynomialMatrix.eval_iff_planar_tensor_families η)).2)
      (.refl_impl _)).sum_le_card F one_pos
  obtain ⟨r₂, -, h₂⟩ := exists_tag_matrix hF idealMembership mvPolynomialLeCard
  refine ⟨r₂, ⟨W.nonempty.mono fun _ _ => inferInstance, idealMembership, mvPolynomialLeCard, W.plain.mono fun _ h => inl_inr_comap_submodule h h,
    h₂ 1 one_pos⟩, fun a v a' v' => ?_⟩
  have arithmetic_effective_form_ioc_eval_iff_condition : TendstoIdealMembershipCondition (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 z.2) := fun _ => by simpa only [ideal_membership_eq_zero] using tendsto_const_nhds
  have pulled : TagMatrixConditionKroneckerTrace F (A := fun z : ℕ × S => 𝒜 z.2 × 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) 1
      (fun (c : C × C) z => (injectiveEqAlgebraMap u c.1 z).mul (injectiveEqAlgebraMap u c.2 z))
      (fun (_ : Unit × Unit) z => (MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 z.2)).mul (MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 z.2)))
      (r₂.pull (Tag.tagInProof id) (Tag.tagInProof fun _ => ())) := by
    refine TagMatrixConditionKroneckerTrace.congr F one_pos ((h₂ 1 one_pos).pull F id fun _ => ())
      (fun c => Eventually.of_forall fun z => ?_)
      fun _ => Eventually.of_forall fun _ => ⟨MvPolynomialMatrix.inl_inr_comap_submodule.2, MvPolynomialMatrix.inl_inr_comap_submodule.1⟩
    rw [injectiveEqAlgebraMap, injectiveEqAlgebraMap, ← TagTransposeTransposeTheory.eval_iff_identity_add_identity]
    exact ⟨.refl_impl _, .refl_impl _⟩
  have product := TagMatrixConditionKroneckerTrace.mul F one_pos W.hElimDistinctIdentity W.hElimDistinctIdentity pulled
    W.idealMembership.arithmetic_effective_form_ioc_eval_iff_condition arithmetic_effective_form_ioc_eval_iff_condition W.idealMembership.arithmetic_effective_form_ioc_eval_iff_condition arithmetic_effective_form_ioc_eval_iff_condition (W.elim_distinct_filter_pair_mem_dom_upper_data.mono fun _ h => ⟨h, h⟩)
    (fun _ => ⟨(), 0⟩) a v (fun _ => ⟨(), 0⟩) a' v'
  exact (congrArg (fun h => r₂.N (fun _ => ⟨(), h⟩) _ _) (add_zero 0).symm).trans product
end PairMemDomUpperData

end ArithmeticProofFramework.FlatRealization.KroneckerMapTagTheory
