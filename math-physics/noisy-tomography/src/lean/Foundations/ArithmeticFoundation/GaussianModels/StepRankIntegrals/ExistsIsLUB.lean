-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.MatrixZMod
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.SubalgebraIsFractionRingCondition
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_eq_enn_real_exists_is_lub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toLatticeSystem.logIndex S - T.toLatticeSystem.logIndex S') := by
  have fin : T.rel S S' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_bound_trans _ _ _)
  rw [← comap_distinct_eq_integral_identity hS hS', comapDistinct, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal fin]

theorem integral_identity_bound (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toLatticeSystem.logIndex S' ≤ T.toLatticeSystem.logIndex S :=
  (T.toLatticeSystem.strict_mono_gt_integral_identity ι).monotone (show (⟨S', hS'⟩ : T.L ι) ≤ ⟨S, hS⟩ from le)

theorem is_lub_eq_v {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toLatticeSystem.logIndex (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toLatticeSystem.logIndex b = v := by
  obtain ⟨b, le, lim'⟩ := T.toLatticeSystem.tendsto_bound_lattice_system ι (fun n => ⟨a n, ha n⟩) mono lim.bddAbove_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.e_real_le_deg (l := atTop) (.tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm
    (by simpa using ENNReal.tendsto_ofReal (lim'.const_sub (T.toLatticeSystem.logIndex b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_bound _ (hU ⟨n, rfl⟩)).trans_eq (rel_eq_enn_real_exists_is_lub b.2 (ha n) (le n))

theorem is_glb_eq_v {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toLatticeSystem.logIndex (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toLatticeSystem.logIndex b = v := by
  obtain ⟨b, le, lim'⟩ := T.toLatticeSystem.tendsto_bound_antitone ι (fun n => ⟨a n, ha n⟩) anti lim.bddBelow_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.e_real_le_deg (l := atTop) (.tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm
    (by simpa using ENNReal.tendsto_ofReal (lim'.sub_const (T.toLatticeSystem.logIndex b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_bound_enn_real (hU ⟨n, rfl⟩) _).trans_eq (rel_eq_enn_real_exists_is_lub (ha n) b.2 (le n))

theorem exists_is_lub {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.scale φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let s : Set (T.L ι) := {J | J.1 ∈ lowerBounds (upperBounds G)}
  have subInProof : ∀ g (hg : g ∈ G), (⟨_, T.sup_scale_mem_L φ g (hG g hg)⟩ : T.L ι) ∈ s :=
    fun g hg U hU => sup_le (hU hg) (hU hφ)
  obtain ⟨N, hN, hvImpl⟩ := RealValuedLattice.exists_is_lub (s := s)
    (fun J hJImpl J' hJ' => ⟨J ⊔ J', fun U hU => sup_le (hJImpl hU) (hJ' hU), le_sup_left, le_sup_right⟩)
    ⟨_, subInProof _ hφ⟩ ⟨_, Set.forall_mem_image.2 fun J hJImpl => integral_identity_bound hS J.2 (hJImpl le)⟩
  refine ⟨N, N.2, fun g hg => le_sup_left.trans (show _ ≤ N.1 from hN.1 (subInProof g hg)),
    fun U hU => T.a_le_b_rel_inf_comm fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hMvPolynomialEqMul⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 hMvPolynomialEqMul.1
  obtain ⟨_, ⟨J, hJImpl, rfl⟩, lt, -⟩ := hvImpl.exists_between (sub_lt_self _ hδ₀)
  refine (T.rel_bound _ (hJImpl hU)).trans ((rel_eq_enn_real_exists_is_lub N.2 J.2 (hN.1 hJImpl)).trans_le ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_comm.1 lt.le)).trans hMvPolynomialEqMul.2.le

end ArithmeticProofFramework.SubalgebraIsFractionRingCondition
