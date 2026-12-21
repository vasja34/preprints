-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.RepresentedGaussianModel
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.GaussianSeedModelTop
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.EvalSub

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction FiniteMassSubmoduleSystem

namespace GaussianSeedModel
variable {m : GaussianSeedModel MixedAlphabetIndex} {J : ColumnFunctional MixedAlphabetIndex} {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (hJImpl : m.IsAdmissibleSubringCondition J) (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration J Δ)
  {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath MixedAlphabetIndex → M.F} (r : RepresentsColumnFunctional PartitionPath.IsFinitelySupportedFiltration J M F)
include hJImpl h r

theorem IsAdmissibleSubringCondition.top_mass {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') (hI : I.Nonempty) (hI' : I'.Nonempty)
    {ι κ : Type} [Fintype ι] [Fintype κ] {S : M.Sub ι} {T : M.Sub κ} (hS : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration F I) ι S)
    (hT : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration F I') κ T) : rank (M := M) (S.rectProd T) = rank S * rank T := by
  have B : ∀ n : ℕ, SubMassClosedStepsData (m.uniformMordellCountSharpEqRoot I) (m.uniformMordellCountSharpEqRoot I') (m.top I) (m.top I') n (1 / (n + 1)) := fun n =>
    (h_c_hl m.mass (m.prod.p_eq_zero hd) (SubmoduleSystem.submodule_system_gt _) (SubmoduleSystem.submodule_system_gt _) (m.step_condition_top I)
      (m.step_condition_top I') (m.top_eq_zero_gaussian_seed_model_top I) (m.top_eq_zero_gaussian_seed_model_top I') (m.top_eq_zero_step_rank_integrals hI) (m.top_eq_zero_step_rank_integrals hI') n (by positivity)).some
  let Q : PartitionPath MixedAlphabetIndex → Prop := fun x => x.IsFiltrationOn I ∨ x.IsFiltrationOn I'
  have chain : ∀ {x : PartitionPath MixedAlphabetIndex} {I₀}, x.IsFiltrationOn I₀ → ∀ᶠ n : ℕ in atTop, (x.lift (n : ℝ≥0) I₀).IsNonnegativeFiltration :=
    fun hx => tendsto_natCast_atTop_atTop.eventually hx.at_top_lift
  refine eval_sub_in_proof (l := atTop) (U := fun n => subRepresentsColumnFunctional Q (approx (B n))) (V := subRepresentsColumnFunctional Q F)
    (r.tendsto_gt_is_homogeneous_subalgebra_condition aeval_iff_imp_map h atTop Q (fun x hx => hx.elim (⟨I, ·⟩) (⟨I', ·⟩)) (.inl PartitionPath.aeval_iff_elim_inr)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => approx_eq_zero (B n))
      (hJImpl.tendsto_gt_approx hd B))
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep)
    (p := fun a => a.1.1.IsFiltrationOn I) (p' := fun a => a.1.1.IsFiltrationOn I')
    (fun a ha => (chain ha).mono fun n hn => step_condition_approx_gaussian_seed_model_top (B n) ha hn a.2)
    (fun a ha => (chain ha).mono fun n hn => step_condition_approx (B n) hd ha hn a.2) (hS.mono ?_) (hT.mono ?_)
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, a), hx⟩, rfl⟩
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, a), hx⟩, rfl⟩

theorem IsAdmissibleSubringCondition.infinite_exists_not_mem_finset : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration F := by
  intro I I' hd ι κ _ _ S T hS hT
  have : Infinite MixedAlphabetIndex := inferInstanceAs (Infinite (ℕ × ℕ))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (I ∪ I')
  obtain ⟨n', hn'⟩ := Infinite.exists_notMem_finset (insert n (I ∪ I'))
  have matrixEqFinitePlace : ∀ (I : Finset MixedAlphabetIndex) (n : MixedAlphabetIndex), ∀ U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration F I,
      SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration F (insert n I)) Unit U := by
    rintro I n _ ⟨x, a, hx, hI, rfl⟩
    exact .gen ⟨x, a, hx, hI.elim_condition_mono_finite (Finset.subset_insert n I), rfl⟩
  refine hJImpl.top_mass h r ?_ (Finset.insert_nonempty n I) (Finset.insert_nonempty n' I')
    (hS.mono (matrixEqFinitePlace I n)) (hT.mono (matrixEqFinitePlace I' n'))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hn hn'
  simp [hd, hn.2, hn'.1, hn'.2.1]

end GaussianSeedModel
end ArithmeticProofFramework
