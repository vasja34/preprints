-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.AntitoneScaling
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.InrBoundBound
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ScalarColumnImageLeS
import ArithmeticFoundation.GaussianModels.CentralLimitModels.LimConstAddLe
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.CellIffAddBoundEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f)
variable (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f) {x : PartitionPath N}
include hQ hf hp
theorem integrable_pos {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (hs : s.IsAdmissible Q) :
    Integrable (fun b => R.T.localRank (R.T.pureHull (R.subSubUZero s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.normLeN (R.subSubUZero s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.normLeN (R.subSubUZero s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.evalIff ξ) ∧
      f (s.evalIff ξ) ≤ ξ * ∫ b, (R.T.localRank (R.T.pureHull (R.subSubUZero s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.integrable_gt_inr_bound hQ hf hp hs, fun φ ξ hφ hξ => ⟨R.integrable_gt_card hQ hf hp hs hφ, ?_⟩⟩
  have hs' : (s.evalIff ξ).IsAdmissible Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have rescale : ∀ g : R.T.Sub ρ → ℝ,
      ∫ b, (g (R.subSubUZero (s.evalIff ξ) b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) =
        ξ * ∫ b, (g (R.subSubUZero s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := fun g => by
    have e := Measure.integral_comp_div (fun b => g (R.subSubUZero s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ξ
    simpa only [R.eval_iff_identity_inr_bound_bound hQ hf hp hs hξ, div_lt_iff₀ hξ, zero_mul, abs_of_pos hξ, smul_eq_mul] using e
  exact ⟨rescale (fun S => R.T.normLeN S φ / φ) ▸ R.card_bound_inr_bound_bound hQ hf hp hs' hφ,
    rescale (fun S => R.T.localRank (R.T.pureHull S)) ▸ R.inr_bound_bound_step_rank_integrals hQ hf hp hs'⟩
end ClosedSubUZeroData

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q J) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : FilteredColumnSystem N ρ κ} {x : PartitionPath N}
include hQ h

private theorem b_gt_pair (hs : s.IsAdmissible Q) (b : ℝ) : R.T.IsPure (R.subSubUZero s b) := by
  have ho := R.norm_identity_le hQ h.columnFunctionalAxioms h.pair hs b
  refine (ClosedSubmoduleSystem.mul_identity_direct_sum_submodules (R.norm_identity_mem hQ h.columnFunctionalAxioms h.pair hs b) ho).2 fun c hc => ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [ClosedSubmoduleSystem.normLeN, ClosedSubmoduleSystem.s_identity ClosedSubmoduleSystem.h_ss_identity_mem, R.T.rel_eq_zero_of_le ho, ENNReal.toReal_zero, zero_mul]
  have e := R.submodule_system_identity_antitone_scaling hQ h.columnFunctionalAxioms h.pair (fun p : {x // Q x} => p.1) (fun p => p.1.dilate c) (fun p => p.2)
    (fun p => hQ.scale p.2 hc) ⟨⟨_, hQ.zero⟩, rfl, PartitionPath.aeval_iff_identity_partition_paths hc⟩ c hc
    (fun v a ξ β hξ hvImpl => by
      rw [← h.scale ⟨v, fun i => (a i).1.dilate (ξ i), β⟩ c hc ⟨fun i => hQ.scale (a i).2 (hξ i), hvImpl⟩]
      simp only [FilteredColumnSystem.evalIff, PartitionPath.eval_iff_identity, mul_comm c (ξ _)])
    s.v (fun i => ⟨s.x i, hs.1 i⟩) (fun i => b - s.β i) zero_le_one
  simp only [R.eval_iff_identity_antitone_scaling hQ h.columnFunctionalAxioms h.pair (hs.1 _) hc, mul_one] at e
  exact e

private theorem card_identity_ideal_bound (hs : s.IsAdmissible Q) :
    J s = ∫ b, (R.T.localRank (R.subSubUZero s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have normLeEval := fun ξ hξ => ((R.integrable_pos hQ h.columnFunctionalAxioms h.pair s hs).2 1 ξ one_pos hξ).2
  simp only [ToRealLeOfLeOfRealLeInfTheory.inr_bound_eq_s_scalar_column_image_le_s (R.b_gt_pair hQ h hs _), div_one] at normLeEval
  refine le_antisymm ?_ (AntitoneIoiTheory.a_le_b_lim_const_add_le fun ξ hξ => (normLeEval ξ hξ).1.trans (h.scale s ξ hξ hs).le)
  simpa only [h.scale s 1 one_pos hs, one_mul] using (normLeEval 1 one_pos).2

variable (r : R.T.DepSubalgebraEndDegreeDepData ℚ)

private theorem sub_measurable (hx : Q x) : IsL2Filtration (L := r.M.Sub Unit) fun b => r.ρ (R.mvPolynomialEqLam x b) := by
  have measurableGtENNReal : Measurable fun z : ℝ => x.norm * z := by fun_prop
  refine MeasurableSetIciMeasureRealComplTheory.antitone_anti (fun _ _ le => r.ρ.mono (R.antitone_in_proof_antitone_scaling hQ h.columnFunctionalAxioms h.pair hx le))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff (by fun_prop) measurableGtENNReal.aemeasurable).2
      ((ProbabilityTheory.memLp_id_gaussianReal 2).const_mul _)
  · obtain ⟨pure, rk⟩ := R.norm_identity_partition_path hQ h.columnFunctionalAxioms h.pair hx b
    rw [FiniteMassSubmoduleSystem.sub_card_eq, r.hMemIntCastSurjectiveAct _ pure.1 pure.2.1, rk, map_measureReal_apply measurableGtENNReal measurableSet_Ici]
    rfl
  · rw [FiniteMassSubmoduleSystem.matrix_eq_range, r.mass, map_measureReal_apply measurableGtENNReal .univ, Set.preimage_univ, probReal_univ]

end ClosedSubUZeroData

theorem ClosedSubUZeroData.exists_integral_model (R : ClosedSubUZeroData Q J) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) :
    ∃ (M : FiniteMassSubmoduleSystem.{0} ℚ) (F : PartitionPath N → M.F), RepresentsColumnFunctional Q J M F := by
  classical
  obtain ⟨r⟩ := R.T.closed_prime (R.end_dep hQ h)
  let F : PartitionPath N → r.M.F := fun x => if hx : Q x then L2Filtration.ofIsL2Filtration _ (R.sub_measurable hQ h r hx) else 0
  have step : ∀ {x}, Q x → ∀ b, (F x).step b = r.ρ (R.mvPolynomialEqLam x b) := fun hx b => by simp only [F, dite_eq_left hx]
  refine ⟨r.M, F, r.mass, L2Filtration.ext (funext fun b => ?_), fun s hs => ?_⟩
  · rw [step hQ.zero, R.aeval_iff_eq_bot_antitone_scaling hQ h.columnFunctionalAxioms h.pair, L2Filtration.step_eq_bot]
    split_ifs
    · rw [← SubmoduleSystem.Sub.n_identity R.T.o, r.top_identity_dep_subalgebra_end_degree_dep_data]
    · exact CompleteRankLattice.a_eq_bot ((r.hMemIntCastSurjectiveAct _ ClosedSubmoduleSystem.sub_eq_zero_direct_sum_submodules.1.1 bot_le).trans ClosedSubmoduleSystem.sub_eq_zero_direct_sum_submodules.2).le
  · have pure := fun i b => (R.norm_identity_partition_path hQ h.columnFunctionalAxioms h.pair (hs.1 i) b).1
    rw [dite_eq_left_of_fintype_gt, jd, R.card_identity_ideal_bound hQ h hs]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [stepCard, submodule_system_identity_gaussian_real_sub, step (hs.1 _)]
    rw [← r.submodule_system_identity_dep_subalgebra_end_degree_dep_data _ fun i => ⟨(pure i _).1, (pure i _).2.1⟩,
      ← r.hMemIntCastSurjectiveAct _ (R.norm_identity_mem hQ h.columnFunctionalAxioms h.pair hs b) (R.norm_identity_le hQ h.columnFunctionalAxioms h.pair hs b)]
    rfl
theorem GaussianFunctionalAxioms.exists_integral_model (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) :
    ∃ (M : FiniteMassSubmoduleSystem.{0} ℚ) (F : PartitionPath N → M.F), RepresentsColumnFunctional Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.genClosure (subStepRankIntegrals Q F) ι = Set.univ :=
  let ⟨R⟩ := u_zero hQ h h.comap_algebra_map
  let ⟨_, _, r⟩ := R.exists_integral_model hQ h
  r.app_identity_finite_mass_systems hQ h

end ArithmeticProofFramework
