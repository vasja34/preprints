-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.StepsClosed
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.RepresentedGaussianModel
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction FiniteMassSubmoduleSystem

theorem PartitionPath.IsFiltrationOn.w_eq_zero_gaussian_seed_model_top {x : PartitionPath MixedAlphabetIndex} {I I' : Finset MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x.IsFiltrationOn I')
    (hd : Disjoint I I') : x = .zero := by
  have h₀ := h.aeval_identity_cat0_geometry h'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at h₀
  funext t
  rw [ElimCondition.aeval_iff_eq_bot]
  split_ifs with ht
  · rw [h₀.neg t ht, ElimCondition.empty_eq_bot_elim_inr, inf_bot_eq]
  · exact top_unique (ElimCondition.empty_eq_top.ge.trans (h₀.pos t (not_le.1 ht)))

theorem PartitionPath.valuation_bound_ne_aeval_iff {I : Finset MixedAlphabetIndex} (hI : I.Nonempty) : PartitionPath.F (coordinatePartition I) ≠ .zero := fun e => by
  obtain ⟨n, hn⟩ := hI
  have h₁ : coordinatePartition I = ⊤ := by simpa [PartitionPath.F, PartitionPath.zero, zero_lt_one.not_ge] using congrFun e 1
  have h₂ : coordinatePartition I (fun _ => 0) fun k => ⟨1, CoordinateAlphabet.two_le k⟩ := h₁ ▸ trivial
  simpa [Fin.ext_iff] using ElimCondition.valuation_bound_iff.1 h₂ n hn

namespace GaussianSeedModel
variable (m : GaussianSeedModel MixedAlphabetIndex)

abbrev uniformMordellCountSharpEqRoot (I : Finset MixedAlphabetIndex) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I) ι S}
abbrev top (I : Finset MixedAlphabetIndex) : m.M.F := m.F (.F (coordinatePartition I))

variable {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}
theorem step_condition_gaussian_seed_model_top (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) : StepConditionStepsClosed (m.uniformMordellCountSharpEqRoot I) (m.F x) :=
  fun a => .gen ⟨x, a, hx, h, rfl⟩
theorem step_condition_top (I : Finset MixedAlphabetIndex) : StepConditionStepsClosed (m.uniformMordellCountSharpEqRoot I) (m.top I) :=
  m.step_condition_gaussian_seed_model_top (PartitionPath.ite_eq_left_eval_iff le_rfl) (PartitionPath.zero_le_one_move le_rfl)
theorem top_eq_zero_gaussian_seed_model_top (I : Finset MixedAlphabetIndex) : (m.top I).firstMoment = 0 :=
  (m.rep.add_eq_range le_top_imp_map m.uniform_mordell_count_sharp_iff_root (PartitionPath.ite_eq_left_eval_iff le_rfl)).1
theorem top_eq_zero_step_rank_integrals (hI : I.Nonempty) (a : ℝ) : (m.top I).rankMeasure {a} = 0 :=
  m.rep.value_eq_zero_sub_eq_app le_top_imp_map m.uniform_mordell_count_sharp_iff_root (PartitionPath.ite_eq_left_eval_iff le_rfl) (PartitionPath.valuation_bound_ne_aeval_iff hI) a
theorem aeval_iff_eq_top (I : Finset MixedAlphabetIndex) (ϱ : ℝ≥0) : m.F (PartitionPath.zero.lift ϱ I) = ϱ • m.top I := by
  rw [m.lift_eq_valuation_bound le_top_imp_map.zero PartitionPath.aeval_iff_elim_inr, m.rep.zero, box_eq_top]
theorem top_eq_lift (h : x.IsFiltrationOn I) {ϱ : ℝ} (hLamBoundBound : 0 ≤ ϱ) (hc : (x.lift ϱ I).IsNonnegativeFiltration) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.lift_identity_block_copies, m.lift_eq_valuation_bound hc (h.lift hLamBoundBound)]

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → PartitionPath MixedAlphabetIndex) (β : κ → ℝ)

def liftGaussianSeedModelTop (I I' : Finset MixedAlphabetIndex) (ϱ realBlockCopies : ℝ) : ℝ :=
  jd v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift realBlockCopies I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem lift_identity_gaussian_seed_model_top (ϱ realBlockCopies : ℝ) : m.liftGaussianSeedModelTop v y y' β I I' ϱ realBlockCopies = m.liftGaussianSeedModelTop v y' y β I' I realBlockCopies ϱ := by
  simp only [liftGaussianSeedModelTop, box_mid_identity_eq (m.F ((y _).lift ϱ I))]

variable {v y y'} (hvImpl : GaussianRealCondition v) (hd : Disjoint I I') (hy : ∀ i, (y i).IsFiltrationOn I) (hy' : ∀ i, (y' i).IsFiltrationOn I')
  {realChainLiftValidData : ℝ} (h₀ : 0 ≤ realChainLiftValidData) (ch : ∀ ϱ ≥ realChainLiftValidData, ∀ i, ((y i).lift ϱ I).IsNonnegativeFiltration) (ch' : ∀ ϱ ≥ realChainLiftValidData, ∀ i, ((y' i).lift ϱ I').IsNonnegativeFiltration)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem lift_identity_step_rank_integrals {ϱ : ℝ} (hLamBoundBound : realChainLiftValidData ≤ ϱ) : m.liftGaussianSeedModelTop v y y' β I I' ϱ ϱ =
    integratedColumnRank m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : FilteredColumnSystem MixedAlphabetIndex ρ κ).mapLabels (PartitionPath.lift ϱ (I ∪ I'))) := by
  rw [dite_eq_left_of_fintype_gt, liftGaussianSeedModelTop]
  congr 1
  funext i
  rw [← m.add I I' _ _ (ch ϱ hLamBoundBound i) (ch' ϱ hLamBoundBound i) ((hy i).lift (h₀.trans hLamBoundBound)) ((hy' i).lift (h₀.trans hLamBoundBound)) hd,
    ← PartitionPath.lift_identity_partition_paths (hy i) (hy' i) hd (h₀.trans hLamBoundBound)]
  rfl

include hvImpl
theorem lift_bound_gaussian_seed_model_top {ϱ σ realBlockCopies : ℝ} (hLamBoundBound : realChainLiftValidData ≤ ϱ) (hσ : ϱ ≤ σ) (hValueNonnegGetIntegral : realChainLiftValidData ≤ realBlockCopies) :
    m.liftGaussianSeedModelTop v y y' β I I' σ realBlockCopies ≤ m.liftGaussianSeedModelTop v y y' β I I' ϱ realBlockCopies := by
  lift σ - ϱ to ℝ≥0 using sub_nonneg.2 hσ with τ hτ
  obtain rfl : σ = ϱ + τ := by rw [hτ]; ring
  have h := card_bound_at_top_ge m.mass hvImpl (τ • m.top I) (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift realBlockCopies I')) β
  rw [L2Filtration.mul_identity_matrix_identity, top_eq_zero_gaussian_seed_model_top, mul_zero, mul_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [liftGaussianSeedModelTop]
  congr 1
  funext i
  rw [← m.top_eq_lift (hy i) (h₀.trans hLamBoundBound) (ch ϱ hLamBoundBound i)]
  exact Indep.elim_shift_eq (m.prod.p_eq_zero hd) (SubmoduleSystem.submodule_system_gt _) (SubmoduleSystem.submodule_system_gt _)
    ((m.step_condition_top I).smul (SubmoduleSystem.submodule_system_gt _) τ) (m.step_condition_gaussian_seed_model_top (ch ϱ hLamBoundBound i) ((hy i).lift (h₀.trans hLamBoundBound)))
    (m.step_condition_gaussian_seed_model_top (ch' realBlockCopies hValueNonnegGetIntegral i) ((hy' i).lift (h₀.trans hValueNonnegGetIntegral)))

theorem l_le_lift {L : ℝ} (lim : Tendsto (fun ϱ => m.liftGaussianSeedModelTop v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ realBlockCopies : ℝ}
    (hLamBoundBound : realChainLiftValidData ≤ ϱ) (hValueNonnegGetIntegral : realChainLiftValidData ≤ realBlockCopies) : L ≤ m.liftGaussianSeedModelTop v y y' β I I' ϱ realBlockCopies := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop realBlockCopies] with σ h h'
  refine (m.lift_bound_gaussian_seed_model_top β hvImpl hd hy hy' h₀ ch ch' hLamBoundBound h (hValueNonnegGetIntegral.trans h')).trans ?_
  rw [lift_identity_gaussian_seed_model_top, m.lift_identity_gaussian_seed_model_top v y]
  exact m.lift_bound_gaussian_seed_model_top β hvImpl hd.symm hy' hy h₀ ch' ch hValueNonnegGetIntegral h' hLamBoundBound

theorem lift_mem_icc {L : ℝ} (lim : Tendsto (fun ϱ => m.liftGaussianSeedModelTop v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (hLamBoundBound : realChainLiftValidData ≤ ϱ) {η : ℝ} (B : SubMassClosedStepsData (m.uniformMordellCountSharpEqRoot I) (m.uniformMordellCountSharpEqRoot I') (m.top I) (m.top I') ϱ η) :
    jd v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.liftGaussianSeedModelTop v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have s := fun i => m.step_condition_gaussian_seed_model_top (ch ϱ hLamBoundBound i) ((hy i).lift ϱ.coe_nonneg)
  have s' := fun i => m.step_condition_gaussian_seed_model_top (ch' ϱ hLamBoundBound i) ((hy' i).lift ϱ.coe_nonneg)
  have up : ∀ σ : ℝ≥0, realChainLiftValidData ≤ ϱ + σ := fun σ => hLamBoundBound.trans (le_add_of_nonneg_right σ.coe_nonneg)
  refine ⟨B.lower hvImpl _ _ β s s' (fun σ i => ?_) L fun τ σ => ?_, B.upper hvImpl _ _ β s s'⟩
  · rw [m.top_eq_lift (hy' i) ϱ.coe_nonneg (ch' ϱ hLamBoundBound i)]
    exact m.step_condition_gaussian_seed_model_top (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ)))
  · simp only [fun i => m.top_eq_lift (hy i) ϱ.coe_nonneg (ch ϱ hLamBoundBound i),
      fun i => m.top_eq_lift (hy' i) ϱ.coe_nonneg (ch' ϱ hLamBoundBound i)]
    exact m.l_le_lift β hvImpl hd hy hy' h₀ ch ch' lim (up τ) (up σ)
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : SubMassClosedStepsData (m.uniformMordellCountSharpEqRoot I) (m.uniformMordellCountSharpEqRoot I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : PartitionPath MixedAlphabetIndex) : B.N.F :=
  if x = .zero then 0 else if x.IsFiltrationOn I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem approx_eq_zero : approx B .zero = 0 := ite_eq_left rfl

theorem step_condition_approx_gaussian_seed_model_top (h : x.IsFiltrationOn I) (hc : (x.lift ϱ I).IsNonnegativeFiltration) : StepConditionStepsClosed B.𝒱 (approx B x) := by
  rw [approx, ite_eq_left h]
  split_ifs
  exacts [.aeval_iff B.closed, B.steps _ (m.step_condition_gaussian_seed_model_top hc (h.lift ϱ.coe_nonneg))]

theorem step_condition_approx (hd : Disjoint I I') (h : x.IsFiltrationOn I') (hc : (x.lift ϱ I').IsNonnegativeFiltration) :
    StepConditionStepsClosed B.subStepsClosed (approx B x) := by
  rw [approx]
  split_ifs with h₀ h₁
  exacts [.aeval_iff B.closed', absurd (h₁.w_eq_zero_gaussian_seed_model_top h hd) h₀,
    B.steps' _ (m.step_condition_gaussian_seed_model_top hc (h.lift ϱ.coe_nonneg))]

open Classical in
theorem dist_le_mul_gaussian_seed_model_top (x : PartitionPath MixedAlphabetIndex) :
    dist (approx B x) (B.G (m.F ((if x.IsFiltrationOn I then x else .zero).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.IsFiltrationOn I then .zero else x).lift ϱ I'))) ≤ 2 * η := by
  have h₁ := B.small
  have h₂ := B.qNeAeval
  have h₃ := (value_nonneg _).trans h₁
  rw [approx]
  split_ifs with h₀ h h
  · subst h₀
    have := dist_bound 0 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [box_eq_top, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    rw [aeval_iff_eq_top, aeval_iff_eq_top]
    exact this.trans (by rw [two_mul]; exact add_le_add h₁ h₂)
  · exact absurd (h₀ ▸ PartitionPath.aeval_iff_elim_inr) h
  · rw [aeval_iff_eq_top, dist_identity_distance_under_scaling]; linarith
  · rw [aeval_iff_eq_top, box_mid_identity_eq, dist_identity_distance_under_scaling]; linarith

theorem IsAdmissibleSubringCondition.tendsto_gt_approx {J : ColumnFunctional MixedAlphabetIndex} (hJImpl : m.IsAdmissibleSubringCondition J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, SubMassClosedStepsData (m.uniformMordellCountSharpEqRoot I) (m.uniformMordellCountSharpEqRoot I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ)
    (hs : s.IsAdmissible fun x => x.IsFiltrationOn I ∨ x.IsFiltrationOn I') :
    Tendsto (fun n => integratedColumnRank (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨v, x, β⟩ := s
  have hvImpl : GaussianRealCondition v := hs.2
  set y : κ → PartitionPath MixedAlphabetIndex := fun i => if (x i).IsFiltrationOn I then x i else .zero with hy₀
  set y' : κ → PartitionPath MixedAlphabetIndex := fun i => if (x i).IsFiltrationOn I then .zero else x i with hDepIdentityGaussianSeedModelTop
  have hy : ∀ i, (y i).IsFiltrationOn I := fun i => by
    simp only [hy₀]; split_ifs with h
    exacts [h, PartitionPath.aeval_iff_elim_inr]
  have hy' : ∀ i, (y' i).IsFiltrationOn I' := fun i => by
    simp only [hDepIdentityGaussianSeedModelTop]; split_ifs with h
    exacts [PartitionPath.aeval_iff_elim_inr, (hs.1 i).resolve_left h]
  have sum : (fun i => (y i).add (y' i)) = x := funext fun i => by
    simp only [hy₀, hDepIdentityGaussianSeedModelTop]; split_ifs
    exacts [PartitionPath.aeval_iff_eq_x _, (PartitionPath.add_comm' _ _).trans (PartitionPath.aeval_iff_eq_x _)]
  have on : FilteredColumnSystem.IsSupportedOn ⟨v, x, β⟩ (I ∪ I') := fun i => sum ▸ (hy i).add (hy' i) hd
  obtain ⟨realChainLiftValidData, hEventuallyAtTop⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all.2 fun i => (hy i).at_top_lift).and
      (eventually_all.2 fun i => (hy' i).at_top_lift)))
  have h₀ := (hEventuallyAtTop realChainLiftValidData le_rfl).1
  have ch := fun ϱ h => (hEventuallyAtTop ϱ h).2.1
  have ch' := fun ϱ h => (hEventuallyAtTop ϱ h).2.2
  have lim : Tendsto (fun ϱ => m.liftGaussianSeedModelTop v y y' β I I' ϱ ϱ) atTop (𝓝 (J ⟨v, x, β⟩)) := by
    refine (hJImpl ⟨v, x, β⟩ (I ∪ I') ⟨fun i => ⟨_, on i⟩, hvImpl⟩ on).congr' ?_
    filter_upwards [eventually_ge_atTop realChainLiftValidData] with ϱ hLamBoundBound
    rw [m.lift_identity_step_rank_integrals β hd hy hy' h₀ ch ch' hLamBoundBound, sum]
  have err : Tendsto (fun n : ℕ => 2 * (Fintype.card ρ + Fintype.card κ : ℝ) * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (Fintype.card ρ + Fintype.card κ : ℝ))
  have is_open_mem_target : ∀ n : ℕ, |integratedColumnRank (approx (B n)) ⟨v, x, β⟩ - jd v (fun i => (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂
      (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) β| ≤ Fintype.card κ * (2 * (1 / (n + 1))) := fun n => by
    rw [dite_eq_left_of_fintype_gt]
    refine (sub_le_dist_step_rank_integrals (B n).mass hvImpl _ _ β).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => dist_le_mul_gaussian_seed_model_top (B n) (x i)
  have largeImpl : ∀ᶠ n : ℕ in atTop, realChainLiftValidData ≤ (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop realChainLiftValidData
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.const_sub (J ⟨v, x, β⟩))
    (by simpa using (lim.comp tendsto_natCast_atTop_atTop).add err) ?_ ?_
  · filter_upwards [largeImpl] with n hn
    have h₁ := (m.lift_mem_icc β hvImpl hd hy hy' h₀ ch ch' lim hn (B n)).1
    have h₂ := (abs_le.1 (is_open_mem_target n)).1
    simp only [one_div] at h₁ h₂
    linarith
  · filter_upwards [largeImpl] with n hn
    have h₁ := (m.lift_mem_icc β hvImpl hd hy hy' h₀ ch ch' lim hn (B n)).2
    have h₂ := (abs_le.1 (is_open_mem_target n)).2
    simp only [one_div, NNReal.coe_natCast] at h₁ h₂
    linarith

end GaussianSeedModel
end ArithmeticProofFramework
