-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeRank
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.GaussianRealSub
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.AntitoneIoiTheory
open SubmoduleSystem SubmoduleSystem.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem scalar_column_image_bound_support_le_card (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).columnImage (fun j => v j i) ≤ isUnitGtElim v U :=
  Finset.le_sup (f := fun i => (U i).columnImage fun j => v j i) (Finset.mem_univ i)

theorem i_sup_mono_le (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : isUnitGtElim v U ≤ isUnitGtElim v V :=
  Finset.sup_mono_fun fun i _ => scalar_column_image_inclusion _ (h i)

theorem scalar_column_image_bound (v : ρ → R) (U : M.Sub Unit) : U.columnImage v ≤ U.pow ρ :=
  (Sub.mono_identity _ (n_identity U).ge).trans (arithmetic_action_sum_mem_le _ U)

theorem sup_le_le (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    isUnitGtElim v U ≤ V.pow ρ := Finset.sup_le fun i _ => (scalar_column_image_inclusion _ (h i)).trans (scalar_column_image_bound _ V)

theorem matrix_eq_inl_inr_bound_le_sum [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : isUnitGtElim (Matrix.fromCols v 1) U = isUnitGtElim v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (Finset.sup_le fun i _ => ?_) fun x hx => ?_)
  · rintro (i | j) -
    · exact (scalar_column_image_bound_support_le_card v (fun i => U (.inl i)) i).trans le_sup_left
    · exact h j ▸ (scalar_column_image_bound _ _).trans le_sup_right
  · exact scalar_column_image_bound_support_le_card (Matrix.fromCols v 1) U (.inl i)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => scalar_column_image_bound_support_le_card (Matrix.fromCols v 1) U (.inr j)
      (scalar_column_image_iff.2 ⟨x j, h j ▸ aeval_mem_submodule_fix_sub.1 hx j, funext fun j' => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply]
end PP

theorem rel_bound_antitone_ioi_theory {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toSubmoduleSystem.Sub Unit) {V : κ → M.toSubmoduleSystem.Sub Unit} {B : M.toSubmoduleSystem.Sub ρ}
    (h : ∀ i, (V i).columnImage (fun j => v j i) ≤ B) : M.rel (isUnitGtElim v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  unfold isUnitGtElim
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_self_add.trans (M.rel_bound_lattice_systems_and_degrees _ _ B)).trans
      (add_le_add ((M.rel_bound _ (h i)).trans (M.rel_bound_finite_mass_submodule_system _ _ _)) ih)

theorem e_nn_real_to_real_sum {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v U) - FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v V) ≤ ∑ i, (FiniteMassSubmoduleSystem.rank (U i) - FiniteMassSubmoduleSystem.rank (V i)) := by
  simp only [← FiniteMassSubmoduleSystem.rel_eq_sub (h _), ← FiniteMassSubmoduleSystem.rel_eq_sub (i_sup_mono_le v h)]
  rw [← ENNReal.toReal_sum fun i _ => FiniteMassSubmoduleSystem.rel_distinct _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => FiniteMassSubmoduleSystem.rel_distinct _ _)
    (rel_bound_antitone_ioi_theory M.toMeasuredSubmoduleSystem v U (scalar_column_image_bound_support_le_card v V))

section Closed
variable {T : ClosedSubmoduleSystem} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem rel_distinct_inr_bound_le_sum (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.scale φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (ClosedSubmoduleSystem.h_s_tendsto_mem φ (T.pow_mem ρ))).2 (T.rel_bound_enn_real ho _)

theorem e_nn_real_to_real_mono_le (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.normLeN S φ ≤ T.normLeN S' φ :=
  ENNReal.toReal_mono (rel_distinct_inr_bound_le_sum ho φ) (T.rel_bound_enn_real le _)

theorem inr_bound_bound_inr_bound_le_sum (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.localRank (T.pureHull S) ≤ T.localRank (T.pureHull S') := by
  refine le_of_tendsto_of_tendsto (ClosedSubmoduleSystem.inr_bound_bound hS (le.trans ho)).2.2 (ClosedSubmoduleSystem.inr_bound_bound hS' ho).2.2 ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ using div_le_div_of_nonneg_right (e_nn_real_to_real_mono_le ho le φ) hφ

theorem inr_bound_eq_card : T.localRank (T.pureHull (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (ClosedSubmoduleSystem.pure_hull_le ClosedSubmoduleSystem.h_ss_identity_mem ClosedSubmoduleSystem.is_pure_pow_and_rank.1 le_rfl) (ClosedSubmoduleSystem.inr_bound_bound ClosedSubmoduleSystem.h_ss_identity_mem le_rfl).2.1,
    ClosedSubmoduleSystem.is_pure_pow_and_rank.2]

theorem monotone_on_gt_ioi (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.normLeN S φ / φ) (Set.Ioi 0) := fun φ hφ φ' hφ' h => by
  have zero : T.normLeN S 0 = 0 := by
    rw [ClosedSubmoduleSystem.normLeN, ClosedSubmoduleSystem.s_identity ClosedSubmoduleSystem.h_ss_identity_mem, T.rel_eq_zero_of_le ho, ENNReal.toReal_zero]
  simpa only [zero, sub_zero] using (ClosedSubmoduleSystem.convex_on_ici hS ho).secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h

theorem inr_bound_le_sum (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.IsPure (U i)) (hV : ∀ i, T.IsPure (V i))
    (h : ∀ i, V i ≤ U i) :
    T.localRank (T.pureHull (isUnitGtElim v U)) - T.localRank (T.pureHull (isUnitGtElim v V)) ≤ ∑ i, (T.localRank (U i) - T.localRank (V i)) := by
  have o : ∀ {U : κ → T.Sub Unit}, (∀ i, T.IsPure (U i)) → isUnitGtElim v U ≤ T.o.pow ρ :=
    fun hU => sup_le_le v fun i => (hU i).2.1.trans (n_identity _).le
  have lim : ∀ {U : κ → T.Sub Unit}, (∀ i, T.IsPure (U i)) →
      Tendsto (fun φ => T.normLeN (isUnitGtElim v U) φ / φ) atTop (𝓝 (T.localRank (T.pureHull (isUnitGtElim v U)))) :=
    fun hU => (ClosedSubmoduleSystem.inr_bound_bound (ClosedSubmoduleSystem.submodule_system_membership_range_gt_rel v fun i => (hU i).1) (o hU)).2.2
  refine le_of_tendsto ((lim hU).sub (lim hV)) ?_
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have nonneg : ∀ i, 0 ≤ φ * (T.localRank (U i) - T.localRank (V i)) := fun i => mul_nonneg hφ.le (sub_nonneg.2
    (ENNReal.toReal_mono (rel_distinct_inr_bound_le_sum (hU i).2.1 1) (T.rel_bound_enn_real (h i) _)))
  have subInProof : T.rel (isUnitGtElim v U) (T.subInProof φ (isUnitGtElim v V)) ≤ ENNReal.ofReal (∑ i, φ * (T.localRank (U i) - T.localRank (V i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i]
    refine (rel_bound_antitone_ioi_theory T.toMeasuredSubmoduleSystem v U (V := fun i => T.subInProof φ (V i)) fun i => ?_).trans
      (Finset.sum_le_sum fun i _ => ?_)
    · have hC : T.o ∈ T.C Unit := n_identity T.o ▸ ClosedSubmoduleSystem.h_ss_identity_mem
      simp only [ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.univ_identity_sup_identity_eq φ hC, n_identity]
      exact (SubmoduleSystem.Sub.sub_direct_sum_submodules _ _ _).trans_le (sup_le_sup (scalar_column_image_bound_support_le_card v V i) (scalar_column_image_bound _ _))
    · simpa only [inf_eq_right.2 (h i)] using (hU i).rel_le_enn_real_direct_sum_submodules (hV i) hφ.le
  have triImpl := T.rel_bound_trans (isUnitGtElim v U) (T.subInProof φ (isUnitGtElim v V)) (T.scale φ (T.o.pow ρ))
  rw [ClosedSubmoduleSystem.subInProof, T.rel_identity] at triImpl
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, rel_distinct_inr_bound_le_sum (o hV) φ⟩)
    (triImpl.trans (add_le_add subInProof le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (rel_distinct_inr_bound_le_sum (o hV) φ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nonneg i), ← Finset.mul_sum] at real
  rw [← sub_div, div_le_iff₀' hφ, sub_le_iff_le_add]
  exact real
end Closed

end ArithmeticProofFramework.AntitoneIoiTheory
