-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FiltrationIsometry
public import ArithmeticFoundation.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule
import ArithmeticFoundation.MetricUltralimits.QuotientAndGradedSystems.SubLeS
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.GenXIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]
open RadialMetricAction
theorem icc_iff {x x' : M.F} (h : L2Filtration.IsOpposite x x') (a : ℝ) (ha : x.rankMeasure {a} = 0) :
    ∃ e : M.toSubmoduleSystem.subalgebraEnd, e * e = e ∧ SubmoduleSystem.Sub.subRealValuedLattice e ⊤ = x.step a ∧ SubmoduleSystem.Sub.subRealValuedLattice (1 - e) ⊤ = x'.step (-a) :=
  SubmoduleSystem.mul_eq_sub (h.is_compl_linear_map ha)
theorem s_eq_step {x x' : M.F} (h : L2Filtration.IsOpposite x x') (_hm : x.firstMoment = 0) (S : M.Sub Unit) : L2Filtration.PairingsCancelAt x x' S ↔
    ∀ a, x.rankMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := h.s_eq_step_shift_is_compl S
def finrankLeMinpoly (f : M.toSubmoduleSystem.subalgebraEnd) : ℝ := rank (SubmoduleSystem.Sub.subRealValuedLattice f (⊤ : M.Sub Unit))
theorem value_nonneg_direct_sum_submodules (f : M.toSubmoduleSystem.subalgebraEnd) : 0 ≤ finrankLeMinpoly f := ENNReal.toReal_nonneg
theorem iff_sub_iff_sub_finrank_le_minpoly {f : M.toSubmoduleSystem.subalgebraEnd} : finrankLeMinpoly f = 0 ↔ f = 0 :=
  ⟨fun h => ComplSubsetComplComplUnionTheory.sub_iff_exists_lim_sig.1 (CompleteRankLattice.a_eq_bot (L := M.Sub Unit) h.le),
    fun h => by rw [finrankLeMinpoly, ComplSubsetComplComplUnionTheory.sub_iff_exists_lim_sig.2 h, rank_bot]⟩
theorem add_le_s (f g : M.toSubmoduleSystem.subalgebraEnd) : finrankLeMinpoly (f + g) ≤ finrankLeMinpoly f + finrankLeMinpoly g :=
  (pow_le_pow_left_succ_le_succ_le (SubmoduleSystem.Sub.add_bound_kill_scalar f g ⊤)).trans (ComplSubsetComplComplUnionTheory.add_bound_exists_lim_sig _ _)
theorem sub_bound_submodule_system_eq (f : M.toSubmoduleSystem.subalgebraEnd) : finrankLeMinpoly (-f) = finrankLeMinpoly f := by rw [finrankLeMinpoly, ComplSubsetComplComplUnionTheory.neg_mem_le_antisymm_eq, finrankLeMinpoly]
theorem mul_bound_in_proof_finrank_le_minpoly (f g : M.toSubmoduleSystem.subalgebraEnd) : finrankLeMinpoly (f * g) ≤ finrankLeMinpoly f ∧ finrankLeMinpoly (f * g) ≤ finrankLeMinpoly g :=
  ⟨pow_le_pow_left_succ_le_succ_le (ComplSubsetComplComplUnionTheory.sub_bound_exists_lim_sig f g), by rw [finrankLeMinpoly, SubmoduleSystem.Sub.mul_identity_kill_scalar]; exact ComplSubsetComplComplUnionTheory.value_nonneg_exists_lim_sig f _⟩
theorem add_identity_finrank_le_minpoly {e e' : M.toSubmoduleSystem.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : finrankLeMinpoly (e + e') = finrankLeMinpoly e + finrankLeMinpoly e' := by
  obtain ⟨sup, inf⟩ := ComplSubsetComplComplUnionTheory.sub_identity_subalgebra_end (ι := Unit) he heImpl h h'
  rw [finrankLeMinpoly, finrankLeMinpoly, finrankLeMinpoly, ← rank_sup_add_rank_inf, ← sup, inf, rank_bot, add_zero]
theorem sub_le_card (f g : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) :
    RealValuedLattice.rankDistance (S.subRealValuedLattice f : M.Sub ι) (S.subRealValuedLattice g) ≤ 2 * Fintype.card ι * finrankLeMinpoly (f - g) := by
  have h₁ : _ ≤ _ * finrankLeMinpoly (f - g) := ComplSubsetComplComplUnionTheory.rel_le_card f g S
  have h₂ : _ ≤ _ * finrankLeMinpoly (g - f) := ComplSubsetComplComplUnionTheory.rel_le_card g f S
  rw [← neg_sub, sub_bound_submodule_system_eq] at h₂
  rw [RealValuedLattice.rank_distance_eq_rel_add_rel]
  linarith
theorem tendsto_gt_submodule_system_finrank_le_minpoly (f : ℕ → M.toSubmoduleSystem.subalgebraEnd)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, rank (SubmoduleSystem.Sub.subRealValuedLattice (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleSystem.subalgebraEnd, Tendsto (fun n => rank (SubmoduleSystem.Sub.subRealValuedLattice (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  ComplSubsetComplComplUnionTheory.exists_lim_sig f h
private def addGroupSeminorm (M : FiniteMassSubmoduleSystem.{u} R) : AddGroupSeminorm M.toSubmoduleSystem.subalgebraEnd where
  toFun := finrankLeMinpoly
  map_zero' := iff_sub_iff_sub_finrank_le_minpoly.2 rfl
  add_le' := add_le_s
  neg' := sub_bound_submodule_system_eq
theorem tendsto_gt_at_top_finrank_le_minpoly {J : Type*} (f : J → M.toSubmoduleSystem.subalgebraEnd) (h : Summable fun j => finrankLeMinpoly (f j)) :
    ∃ g : M.toSubmoduleSystem.subalgebraEnd, Tendsto (fun s : Finset J => finrankLeMinpoly (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let := (addGroupSeminorm M).toSeminormedAddCommGroup
  have : CompleteSpace M.toSubmoduleSystem.subalgebraEnd := Metric.complete_of_cauchySeq_tendsto fun a ha => by
    simp only [Metric.cauchySeq_iff, dist_eq_norm] at ha
    exact (tendsto_gt_submodule_system_finrank_le_minpoly a ha).imp fun g hg => tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem app_identity_finrank_le_minpoly (f : M.toSubmoduleSystem.subalgebraEndˣ) :
    ∃ φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem, SubAppCondition φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.subRealValuedLattice f.1 := by
  obtain ⟨φ, hφ⟩ := SubmoduleSystem.app_identity_finrank_le_minpoly f
  have inj : Function.Injective f.1.1 :=
    Function.LeftInverse.injective fun w => LinearMap.congr_fun (congrArg Subtype.val f.inv_mul) w
  exact ⟨φ, fun ι _ A => by rw [hφ, ComplSubsetComplComplUnionTheory.add_zero_exists_lim_sig inj], hφ⟩
theorem submodule_system_le_s {Ω : Type*} [MeasurableSpace Ω] (C : MeasurableSpaceMeasureFinCellData Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.toSubmoduleSystem.subalgebraEnd, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → SubmoduleSystem.Sub.subRealValuedLattice (e E) ⊤ = C.cell E) ∧
      ∀ S, C.MeasurableSetCellCondition S ↔ ∀ E, MeasurableSet E → SubmoduleSystem.Sub.subRealValuedLattice (e E) S ≤ S := by
  obtain ⟨e, he⟩ := ComplSubsetComplComplUnionTheory.subalgebra_end_eq_sub C
  exact ⟨e, ComplSubsetComplComplUnionTheory.univ_eq_one_sub_le_s he, fun _ _ => ComplSubsetComplComplUnionTheory.inter_eq_mul he, fun _ _ => ComplSubsetComplComplUnionTheory.union_eq_add_sub_le_s he, fun E hE => (he E hE).2.1,
    ComplSubsetComplComplUnionTheory.sub_le_s_quotient_and_graded_systems he⟩
theorem gen_x_identity {x x' : M.F} (h : L2Filtration.IsOpposite x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, L2Filtration.PairingsCancelAt x x' U)
    {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) : L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub ι x) (subFiniteMassSubmoduleSystemSub ι x') S := ComplSubsetComplComplUnionTheory.gen_x_identity h h𝒰 hS
theorem x_identity_gen_x_identity (x : M.F) : subFiniteMassSubmoduleSystemSub Unit x = x := ComplSubsetComplComplUnionTheory.x_identity_gen_x_identity x
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
