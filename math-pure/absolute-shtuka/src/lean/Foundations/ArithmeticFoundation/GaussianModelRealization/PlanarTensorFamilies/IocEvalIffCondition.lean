-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.AdjoinLimits

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {D S C R : Type}

private theorem tendsto_in_proof_ioc_eval_iff_condition {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ} {g : D → ℝ} {a : ℝ}
    (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m))) (hg : Tendsto g 𝒟 (𝓝 a)) :
    Tendsto f (isHomogeneousEqMatrix 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U hU => filter_iff_ultrafilter_rec.2 ?_
  filter_upwards [h, hg (hU.2.mem_nhds hU.1)] with m hm hMeasurableSetIdentity
  exact hm (hU.2.mem_nhds hMeasurableSetIdentity)

def injectiveEqAlgebraMap {𝒜 : S → Type} (u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)) (c : C) (z : ℕ × S) : MvPolynomialMatrix (𝒜 z.2) :=
  (u c z.2).evalIff (1 / (z.1 + 1))

def IdealMembershipCondition (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).idealMembership ≤ B

def IocEvalIffCondition (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] (u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ))
    (t : R → ∀ σ, MvPolynomialMatrix (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱, (evalEqZero 1 ((t k σ).evalIff η) ((u c σ).evalIff η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.IsPositivelyHomogeneous) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, MvPolynomialMatrix (𝒜 σ)}

private theorem tendsto_gt_lam_ioc_eval_iff_condition : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) elimDistinct (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

theorem IdealMembershipCondition.arithmetic_effective_form_ioc_eval_iff_condition (h : IdealMembershipCondition (𝒱 : Filter S) u) :
    TendstoIdealMembershipCondition (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) (injectiveEqAlgebraMap u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have hlim : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1) * B) (isHomogeneousEqMatrix elimDistinct 𝒱) (𝓝 0) :=
    tendsto_in_proof_ioc_eval_iff_condition (g := fun m : ℕ => (1 : ℝ) / (m + 1) * B) (.of_forall fun _ => tendsto_const_nhds)
      (by simpa only [zero_mul] using tendsto_gt_lam_ioc_eval_iff_condition.mul_const B)
  refine squeeze_zero' (.of_forall fun _ => MvPolynomialMatrix.value_nonneg_planar_tensor_families _) (filter_iff_ultrafilter_rec.2 (.of_forall fun m => ?_)) hlim
  filter_upwards [hB] with σ hσ
  have hδ : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
  exact ((u c σ).eval_iff_eq_mul_planar_tensor_families hδ).trans_le (mul_le_mul_of_nonneg_left hσ hδ)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem IdealMembershipCondition.ioc_le_b (h : IdealMembershipCondition (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).idealMembership ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => B (c i)
  exact ⟨M, eventually_all.2 fun i => (hB (c i)).mono fun _ hσ => hσ.trans (hM i)⟩

private theorem IocEvalIffCondition.ioc_le_b (h : IocEvalIffCondition F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), ∀ k i,
      (evalEqZero 1 ((t (r k) σ).evalIff η) ((u (c i) σ).evalIff η)).ex F 1 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : κ × ι => B (c p.2) (r p.1)
  exact ⟨M, fun η hη => eventually_all.2 fun k => eventually_all.2 fun i =>
    (hB (c i) (r k) η hη).mono fun _ hσ => hσ.trans (hM (k, i))⟩

section EtaleCoordinatesFrameCurParData
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (SlopeMonoAdjacentGeomMeanLeArithTheory.evalIffAdjoinLimits (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ) (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem ioc_le_b_ioc_eval_iff_condition (hu : IdealMembershipCondition (𝒱 : Filter S) u) (ht : IdealMembershipCondition (𝒱 : Filter S) t)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨carrierIocEvalIffCondition, aevalIocEvalIffCondition⟩ := hu.ioc_le_b fun i => (a i).c
  obtain ⟨SubmoduleMatrixCondition, hValuationEqBy⟩ := ht.ioc_le_b fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.ioc_le_b (fun i => (a i).c) fun k => (b k).c
  exact ⟨_, fun η hη => (aevalIocEvalIffCondition.and (hValuationEqBy.and (hB η hη))).mono fun σ ⟨h1, h2, h3⟩ =>
    SlopeMonoAdjacentGeomMeanLeArithTheory.eval_iff_le_exp F _ _ _ _ m (R := max 0 (max carrierIocEvalIffCondition SubmoduleMatrixCondition)) hη (le_max_left ..)
      (fun k => le_max_of_le_right (le_max_of_le_right (h2 k)))
      (fun i => le_max_of_le_right (le_max_of_le_left (h1 i))) h3⟩

private theorem ioc_membership (hu : IdealMembershipCondition (𝒱 : Filter S) u) (ht : IdealMembershipCondition (𝒱 : Filter S) t)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧ Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := ioc_le_b_ioc_eval_iff_condition b a m hu ht hb
  have h0 (η σ) : 0 ≤ val F u t b a m η σ := KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..
  have hG (η) (hη : η ∈ Set.Ioc (0 : ℝ) 1) : Tendsto (val F u t b a m η) 𝒱 (𝓝 (ultralimit 𝒱 (val F u t b a m η))) :=
    tendsto_tendsto_gt 𝒱 ((hB η hη).mono fun σ hσ => (abs_of_nonneg (h0 η σ)).trans_le hσ)
  have hconv : ConvexOn ℝ (Set.Ioc 0 1) fun η => ultralimit 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p θ hp hθ convexIoc => ?_⟩
    obtain rfl : p = 1 - θ := eq_sub_of_add_eq convexIoc
    exact le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hθ convexIoc))
      (((hG x hx).const_mul (1 - θ)).add ((hG y hy).const_mul θ))
      fun σ => SlopeMonoAdjacentGeomMeanLeArithTheory.eval_iff_bound F _ _ _ _ m x y ⟨hθ, sub_nonneg.1 hp⟩
  obtain ⟨L, hL⟩ := SlopeMonoAdjacentGeomMeanLeArithTheory.tendsto_gt_adjoin_limits (B := B) hconv fun η hη =>
    ⟨ge_of_tendsto' (hG η hη) (h0 η), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem tendsto_gt_ioc_eval_iff_condition (hu : IdealMembershipCondition (𝒱 : Filter S) u) (ht : IdealMembershipCondition (𝒱 : Filter S) t)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (adjoinIdentity s (fun k => (injectiveEqAlgebraMap t (b k).c z).up (-(s * (b k).h)))
        (fun i => (injectiveEqAlgebraMap u (a i).c z).up (s * (a i).h)) m).ex F s) (isHomogeneousEqMatrix elimDistinct 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := ioc_membership b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) elimDistinct (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [zero_div] using tendsto_gt_lam_ioc_eval_iff_condition.div_const s,
      .of_forall fun n => show (0 : ℝ) < 1 / (n + 1) / s by positivity⟩
  refine tendsto_in_proof_ioc_eval_iff_condition ?_ (hL.comp hη)
  filter_upwards [hη (Ioc_mem_nhdsGT one_pos)] with n hn
  exact (hG _ hn).congr fun σ => (SlopeMonoAdjacentGeomMeanLeArithTheory.adjoin_identity_eq_eval_iff F _ _ _ _ m hF hs _).symm

end EtaleCoordinatesFrameCurParData

include hF in
theorem exists_elim_distinct_filter (hu : IdealMembershipCondition (𝒱 : Filter S) u) (ht : IdealMembershipCondition (𝒱 : Filter S) t)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u t) : ∃ r : CardMonoCondition C R, r.LocSubmoduleConditionScalarSubmoduleMaps ∧ ∀ s > (0 : ℝ),
      TagMatrixConditionKroneckerTrace F (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) s (injectiveEqAlgebraMap u) (injectiveEqAlgebraMap t) r := by
  have hδ (n : ℕ) : (1 : ℝ) / (n + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)⟩
  have pairElimPos (c k) : ∃ B : ℝ, ∀ᶠ z in (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)),
      (evalEqZero 1 (injectiveEqAlgebraMap t k z) (injectiveEqAlgebraMap u c z)).ex F 1 ≤ B := by
    obtain ⟨B, hB⟩ := hb c k
    refine ⟨B, filter_iff_ultrafilter_rec.2 (.of_forall fun n => ?_)⟩
    filter_upwards [hB _ (hδ n)] with σ hσ
    exact hσ
  obtain ⟨r, hr, hshift⟩ := exists_data_at_to_nn_real F (𝒜 := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱) one_pos (injectiveEqAlgebraMap u) (injectiveEqAlgebraMap t)
    hu.arithmetic_effective_form_ioc_eval_iff_condition ht.arithmetic_effective_form_ioc_eval_iff_condition pairElimPos
  refine ⟨r, hshift, fun s hs ι κ _ _ b a m => ?_⟩
  obtain ⟨L, hL⟩ := tendsto_gt_ioc_eval_iff_condition hF b a m hu ht hb
  rw [tendsto_nhds_unique (hr b a m) (hL 1 one_pos)]
  exact hL s hs

end ArithmeticProofFramework.FlatRealization
