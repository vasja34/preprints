-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.BelowKillAckMembershipKillData
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Reindex
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.MeasureEqProd
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.LeLengthAppendOfLengthEqZero
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.CellIffAddBoundEq

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory

theorem integral_eq_mul_matrix_identity (p q s : ℝ) : ∫ z, z.1 * z.2 ∂measureTaggedFunctionalRealization p q s = p * q := by
  have sq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have one : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable one_le_two
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have form : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) := fun z => by ring
  rw [integral_eq_gaussian_real p q s (f := fun z => z.1 * z.2) (by fun_prop)]
  simp only [form]
  rw [integral_add ((sq.comp_fst _).const_mul _) ((one.mul_prod one).const_mul _), integral_const_mul,
    integral_const_mul, integral_prod_mul (fun t : ℝ => t) fun t : ℝ => t, integral_fun_fst fun t : ℝ => t ^ 2, second]
  simp

variable {C R J : Type} {r : CardMonoCondition C R} {ρ : PreorderSubMonotoneTagData r} {c₀ : C} {r₀ : R}

theorem trace_eq_zero_matrix_identity (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.K k₀ ≤ ρ.aevalEqRange k₀ γ c b :=
  (ρ.is_glb_eq_mul k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem le_rfl_zero_mul_le (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.is_glb_eq_mul k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero, h]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : EuclideanSpaceInnerCondition r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem rel_eq_one (ρ : PreorderSubMonotoneTagData r) (j : J) : ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  have one := h.ack_membership_eq_exp hc hr j le_rfl 0 0
  rw [hc] at one
  simp [ρ.M.rel_identity, ρ.rel_eq_enn_real_reindex, one]

variable (W : SubReadSurjReadData ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem sub_eq_one_matrix_identity (j : J) : W.N.mass = 1 := by
  rw [← FiniteMassSubmoduleSystem.matrix_eq_range, IciInnerProductSpaceTheory.sub_eq_rel_le_length_append_of_length_eq_zero W le_sup_right, rel_eq_one h hc hr ρ j, ENNReal.toReal_one]

theorem read_gt_matrix_identity (j : J) : IsL2Filtration fun b => W.read Unit (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine MeasurableSetIciMeasureRealComplTheory.antitone_anti (fun _ _ hb => (W.read Unit).mono (ρ.univ_in_proof_reindex _ _ le_rfl hb))
    ((gaussianReal 0 1).map fun z => √(G j j) * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 ((memLp_id_gaussianReal 2).const_mul _)
  · rw [IciInnerProductSpaceTheory.read_eq_rel W (trace_eq_zero_matrix_identity ρ _ _ _ _) (le_rfl_zero_mul_le ρ _ (hc j) _ _), h.rel_eq_enn_real_aeval_eq_range hc hr, Real.exp_zero, one_mul,
      map_measureReal_apply (by fun_prop) measurableSet_Ici]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [FiniteMassSubmoduleSystem.matrix_eq_range, sub_eq_one_matrix_identity h hc hr W j, probReal_univ]

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem read_read_identity (a b : ℝ) : FiniteMassSubmoduleSystem.rank (M := W.N) (W.read Unit (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j') 0 b)) = bivariateGaussianTail p q s a b := by
  rw [← IciInnerProductSpaceTheory.read_identity W (trace_eq_zero_matrix_identity ρ _ _ _ _) (le_rfl_zero_mul_le ρ _ (hc j) _ _) (trace_eq_zero_matrix_identity ρ _ _ _ _) (le_rfl_zero_mul_le ρ _ (hc j') _ _),
    ← FiniteMassSubmoduleSystem.sub_card_eq, IciInnerProductSpaceTheory.read_eq_rel W (le_inf (trace_eq_zero_matrix_identity ρ _ _ _ _) (trace_eq_zero_matrix_identity ρ _ _ _ _))
      (inf_le_left.trans (le_rfl_zero_mul_le ρ _ (hc j) _ _)), h.rel_eq_enn_real_below_kill_ack_membership_kill_data hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem matrix_identity_step {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j') 0 b)) : RadialMetricAction.conePairing x y = G j j' := by
  have law : L2Filtration.jointRankMeasure x y = measureTaggedFunctionalRealization p q s := L2Filtration.measure_identity x y fun a b => by
    rw [real_identity_measure_eq_prod, hx, hy, FiniteMassSubmoduleSystem.sub_card_eq, read_read_identity h hc hr W hp hq hs]
  rw [L2Filtration.low_identity, law, integral_eq_mul_matrix_identity, hq]

end ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
