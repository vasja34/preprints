-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeRank
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubOrderIso
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.AppBot
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open SubmoduleSystem SubmoduleSystem.Sub

namespace ToOrderEmbeddingOfMapLEIffTheory
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : ClosedSubmoduleSystem) (ι : Type) [Fintype ι] : T.Sub ι := T.scale 1 (T.o.pow ι)

theorem low_membership : low T ι ∈ T.C ι := T.scale_mem_C 1 _ ClosedSubmoduleSystem.h_ss_identity_mem
theorem low_bound : low T ι ≤ T.o.pow ι := T.scale_le 1 zero_le_one _ ClosedSubmoduleSystem.h_ss_identity_mem
theorem submodule_system_sub_mem : T.o ∈ T.C Unit := n_identity T.o ▸ ClosedSubmoduleSystem.h_ss_identity_mem
theorem low_identity_lift : low T ι = (T.scale 1 T.o).pow ι := ClosedSubmoduleSystem.univ_identity_sup_identity_eq 1 submodule_system_sub_mem
theorem low_bound_lift (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [low_identity_lift, low_identity_lift]
  exact arithmetic_action_sum_mem_le t _
theorem low_identity_finite_mass_systems : low T (ι ⊕ κ) = (low T ι).directSum (low T κ) := by
  rw [low_identity_lift, low_identity_lift, low_identity_lift, direct_sum_submodules_identity_rel_bound]
theorem rel_distinct_lift {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (ClosedSubmoduleSystem.h_s_tendsto_mem 1 (T.pow_mem ι))).2 (T.rel_bound_enn_real ho _)
theorem mono_identity_le (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (mono_identity t ho).trans (arithmetic_action_sum_mem_le t _)
theorem direct_sum_submodules_bound_lift {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.directSum B ≤ T.o.pow (ι ⊕ κ) := (direct_sum_submodules_bound ho ho').trans (direct_sum_submodules_identity_rel_bound _).ge
theorem h_s_mem {S : T.Sub ι} (hS : S ∈ T.C ι) : T.subInProof 1 S ∈ T.C ι := (T.C ι).sup_mem hS low_membership
theorem matrix_gt_lift {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.subInProof 1 S ≤ T.o.pow ι := sup_le ho low_bound
theorem s_identity_lift {S : T.Sub ι} (h : low T ι ≤ S) : T.subInProof 1 S = S := sup_eq_left.2 h

structure Lift (T : ClosedSubmoduleSystem) (R : Type) [CommRing R] where
  M : FiniteMassSubmoduleSystem.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  logLeNatAbs : ∀ {ι} [Fintype ι] (X : M.Sub ι), FiniteMassSubmoduleSystem.rank X = T.localRank (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (intMatrixCast R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.comap (intMatrixCast R t)) = (above X).comap t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem z_mod_iff (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem low_bound (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem above_bound (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem sub_eq_cast_succ : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, hX⟩ := (l.range (T.o.pow ι)).2 ⟨ClosedSubmoduleSystem.h_ss_identity_mem, ToOrderEmbeddingOfMapLEIffTheory.low_bound, le_rfl⟩
  exact le_antisymm (l.above_bound ⊤) (hX ▸ l.above.monotone le_top)
theorem above_eq_low : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, hX⟩ := (l.range (low T ι)).2 ⟨low_membership, le_rfl, ToOrderEmbeddingOfMapLEIffTheory.low_bound⟩
  exact le_antisymm (hX ▸ l.above.monotone bot_le) (l.low_bound ⊥)
theorem above_identity (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, hZImpl⟩ := (l.range (l.above X ⊔ l.above Y)).2
    ⟨(T.C ι).sup_mem (l.z_mod_iff X) (l.z_mod_iff Y), le_sup_of_le_left (l.low_bound X), sup_le (l.above_bound X) (l.above_bound Y)⟩
  refine le_antisymm (hZImpl ▸ l.above.monotone (sup_le ?_ ?_))
    (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  exacts [l.above.le_iff_le.1 (hZImpl ▸ le_sup_left), l.above.le_iff_le.1 (hZImpl ▸ le_sup_right)]
theorem above_identity_icc_sub (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, hZImpl⟩ := (l.range (l.above X ⊓ l.above Y)).2
    ⟨(T.C ι).inf_mem (l.z_mod_iff X) (l.z_mod_iff Y), le_inf (l.low_bound X) (l.low_bound Y), inf_le_of_left_le (l.above_bound X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right))
    (hZImpl ▸ l.above.monotone (le_inf ?_ ?_))
  exacts [l.above.le_iff_le.1 (hZImpl ▸ inf_le_left), l.above.le_iff_le.1 (hZImpl ▸ inf_le_right)]
theorem above_identity_lift (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.directSum Y : l.M.Sub (ι ⊕ κ)) = (l.above X).directSum (l.above Y) := by
  have cast : ∀ {α β : Type} (f : α → β), selImpl R f = intMatrixCast R (selImpl ℤ f) := fun f =>
    (mul_vec_lin_in_proof_matrix_action_and_direct_sum (Int.castRingHom R) f).symm
  rw [direct_sum_submodules_eq_comap, above_identity_icc_sub, cast, cast, l.comap, l.comap, ← inf_inf_distrib_right, ← direct_sum_submodules_eq_comap,
    inf_eq_left.2 (direct_sum_submodules_bound_lift (l.above_bound X) (l.above_bound Y))]
theorem mass_eq : l.M.mass = 1 := by
  rw [FiniteMassSubmoduleSystem.mass, l.logLeNatAbs, sub_eq_cast_succ, ClosedSubmoduleSystem.is_pure_pow_and_rank.2, Fintype.card_unit, Nat.cast_one]

def isTranscendenceBasisInProof (l : Lift T ℤ) {N : FiniteMassSubmoduleSystem.{0} R} (B : FiniteMassSubmoduleSystem.AppSubMatrixDistribSMulData l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := (B.app _).symm.surjective.exists.symm.trans (l.range S)
  logLeNatAbs X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    simpa [B.hSubGt] using l.logLeNatAbs A
  map t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.map (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).map t ⊔ _
    rw [← B.kroneckerMapApplyOneApplyEq, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.map t A
  comap t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.comap (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).comap t ⊓ _
    rw [← B.hAppIdentity, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.comap t A
end Lift

theorem pow_bound_zero_le_one_le : T.scale 1 T.o ≤ T.o := T.scale_le 1 zero_le_one _ submodule_system_sub_mem
theorem rel_distinct_range_gt_rel : T.rel T.o (T.scale 1 T.o) ≠ ∞ := by
  simpa only [low, n_identity] using rel_distinct_lift (le_refl (T.o.pow Unit))

abbrev submoduleMembershipSumProductFormulas (T : ClosedSubmoduleSystem) : FiniteMassSubmoduleSystem.{0} ℤ := T.toCompleteMeasuredSubmoduleSystem.sNeMass T.o (T.scale 1 T.o) pow_bound_zero_le_one_le rel_distinct_range_gt_rel

def valuationIdentityLabelSpaceGeometry : (submoduleMembershipSumProductFormulas T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (MapRelIffMapInfTheory.up ι).symm (CompleteMeasuredSubmoduleSystem.lift X)) fun _ _ =>
    (MapRelIffMapInfTheory.up ι).symm.le_iff_le.trans CompleteMeasuredSubmoduleSystem.lift_iff

theorem valuation_identity_eq_lift (X : (submoduleMembershipSumProductFormulas T).Sub ι) : MapRelIffMapInfTheory.up ι (valuationIdentityLabelSpaceGeometry X) = CompleteMeasuredSubmoduleSystem.lift X := (MapRelIffMapInfTheory.up ι).apply_symm_apply _
theorem valuation_identity_identity_finite_mass_systems (X Y : (submoduleMembershipSumProductFormulas T).Sub ι) : valuationIdentityLabelSpaceGeometry (X ⊓ Y) = valuationIdentityLabelSpaceGeometry X ⊓ valuationIdentityLabelSpaceGeometry Y :=
  (congrArg (MapRelIffMapInfTheory.up ι).symm (CompleteMeasuredSubmoduleSystem.infinite_place_eq_finrank X Y)).trans ((MapRelIffMapInfTheory.up ι).symm.map_inf _ _)
theorem valuation_identity_identity_lift_finite_mass_systems (X Y : (submoduleMembershipSumProductFormulas T).Sub ι) : valuationIdentityLabelSpaceGeometry (X ⊔ Y) = valuationIdentityLabelSpaceGeometry X ⊔ valuationIdentityLabelSpaceGeometry Y :=
  (congrArg (MapRelIffMapInfTheory.up ι).symm (CompleteMeasuredSubmoduleSystem.lift_identity_congr_arg X Y)).trans ((MapRelIffMapInfTheory.up ι).symm.map_sup _ _)
theorem valuation_identity_eq_low : valuationIdentityLabelSpaceGeometry (⊥ : (submoduleMembershipSumProductFormulas T).Sub ι) = low T ι :=
  (MapRelIffMapInfTheory.up ι).symm_apply_eq.2 <| CompleteMeasuredSubmoduleSystem.lift_eq_succ.trans <| by rw [low_identity_lift, MapRelIffMapInfTheory.pow_le_add_sub_order_iso]
theorem valuation_identity_identity_monotone : valuationIdentityLabelSpaceGeometry (⊤ : (submoduleMembershipSumProductFormulas T).Sub ι) = T.o.pow ι :=
  (MapRelIffMapInfTheory.up ι).symm_apply_eq.2 <| CompleteMeasuredSubmoduleSystem.lift_eq_cast_succ.trans <| by rw [MapRelIffMapInfTheory.pow_le_add_sub_order_iso]
theorem valuation_identity_identity_lift (t : Matrix κ ι ℤ) (X : (submoduleMembershipSumProductFormulas T).Sub ι) :
    valuationIdentityLabelSpaceGeometry (X.map t : (submoduleMembershipSumProductFormulas T).Sub κ) = (valuationIdentityLabelSpaceGeometry X).map t ⊔ low T κ :=
  (MapRelIffMapInfTheory.up κ).symm_apply_eq.2 <| (CompleteMeasuredSubmoduleSystem.lift_identity t X).trans <| by
    rw [OrderIso.map_sup, MapRelIffMapInfTheory.map_matrix_identity_sub_order_iso, low_identity_lift, MapRelIffMapInfTheory.pow_le_add_sub_order_iso, valuation_identity_eq_lift]
theorem valuation_identity_identity_matrix (t : Matrix κ ι ℤ) (X : (submoduleMembershipSumProductFormulas T).Sub κ) :
    valuationIdentityLabelSpaceGeometry (X.comap t : (submoduleMembershipSumProductFormulas T).Sub ι) = (valuationIdentityLabelSpaceGeometry X).comap t ⊓ T.o.pow ι :=
  (MapRelIffMapInfTheory.up ι).symm_apply_eq.2 <| (CompleteMeasuredSubmoduleSystem.lift_identity_s_ne_mass t X).trans <| by
    rw [OrderIso.map_inf, MapRelIffMapInfTheory.comap_submodule_identity_sub_order_iso, MapRelIffMapInfTheory.pow_le_add_sub_order_iso, valuation_identity_eq_lift]
theorem rel_eq_submodule_membership (X Y : (submoduleMembershipSumProductFormulas T).Sub ι) : T.rel (valuationIdentityLabelSpaceGeometry X) (valuationIdentityLabelSpaceGeometry Y) = (submoduleMembershipSumProductFormulas T).rel X Y := by
  rw [← MapRelIffMapInfTheory.rel_identity_sub_order_iso T.toMeasuredSubmoduleSystem, valuation_identity_eq_lift, valuation_identity_eq_lift]
  rfl
theorem space_ne_zero {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (submoduleMembershipSumProductFormulas T).Sub ι, valuationIdentityLabelSpaceGeometry X = S :=
  ⟨CompleteMeasuredSubmoduleSystem.finrankBound pow_bound_zero_le_one_le rel_distinct_range_gt_rel (MapRelIffMapInfTheory.up ι S), (MapRelIffMapInfTheory.up ι).symm_apply_eq.2 <| (MapRelIffMapInfTheory.order_iso_map_sup_eq pow_bound_zero_le_one_le S).trans <|
    by rw [inf_eq_left.2 ho, ← low_identity_lift, sup_eq_left.2 h]⟩

private theorem y_mem_s_lift {S S' : T.Sub ι} (e : S = S') (h : S' ∈ T.C ι) : S ∈ T.C ι := e ▸ h

theorem submodule_membership_valuation : SubBotInfAppData (M := (submoduleMembershipSumProductFormulas T).toSubmoduleSystem) fun ι _ => {X | valuationIdentityLabelSpaceGeometry X ∈ T.C ι} where
  bot _ _ := y_mem_s_lift valuation_identity_eq_low low_membership
  inf {ι} _ X Y hX hY := y_mem_s_lift (valuation_identity_identity_finite_mass_systems X Y) ((T.C ι).inf_mem hX hY)
  sup {ι} _ X Y hX hY := y_mem_s_lift (valuation_identity_identity_lift_finite_mass_systems X Y) ((T.C ι).sup_mem hX hY)
  map {_ κ} _ _ t X hX := y_mem_s_lift (valuation_identity_identity_lift t X) ((T.C κ).sup_mem (T.map_mem_C t _ hX) low_membership)
  comap t X hX :=
    y_mem_s_lift ((valuation_identity_identity_matrix t X).trans (inf_comm _ _)) (T.inf_comap_mem_C t _ ClosedSubmoduleSystem.h_ss_identity_mem _ hX)

theorem submodule_membership_sub (ι : Type) [Fintype ι] :
    RealValuedLattice.rankClosure (L := (submoduleMembershipSumProductFormulas T).Sub ι) {X | valuationIdentityLabelSpaceGeometry X ∈ T.C ι} ⊆ {X | valuationIdentityLabelSpaceGeometry X ∈ T.C ι} := by
  intro X hX
  choose Y hY d using fun n : ℕ => hX (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine T.L_le_C ι (T.closed (fun n => valuationIdentityLabelSpaceGeometry (Y n)) _ (fun n => ?_) ?_)
  · have h := T.sup_scale_mem_L 1 _ (hY n)
    rwa [sup_eq_left.2 (valuation_identity_eq_low.ge.trans (valuationIdentityLabelSpaceGeometry.monotone bot_le))] at h
  · have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => RealValuedLattice.rank_distance_nonneg X (Y n)) (fun n => (d n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    refine lim.congr fun n => ?_
    rw [rel_eq_submodule_membership, rel_eq_submodule_membership, FiniteMassSubmoduleSystem.rel_eq_enn_real_lattice_system, FiniteMassSubmoduleSystem.rel_eq_enn_real_lattice_system, RealValuedLattice.sup_comm_inf_comm_eq, RealValuedLattice.rank_distance_eq_rel_add_rel,
      ENNReal.ofReal_add (RealValuedLattice.rel_nonneg ..) (RealValuedLattice.rel_nonneg ..)]

theorem exists_lift_impl (T : ClosedSubmoduleSystem) : Nonempty (Lift T ℤ) := by
  refine ⟨FiniteMassSubmoduleSystem.subringLinearMap _ (FiniteMassSubmoduleSystem.sub_rel submodule_membership_valuation submodule_membership_sub), fun {ι} _ => OrderEmbedding.ofMapLEIff
    (fun X => valuationIdentityLabelSpaceGeometry (submodule_membership_valuation.finsetInclusion.app ι X)) fun _ _ => valuationIdentityLabelSpaceGeometry.le_iff_le, fun {ι} _ S => ⟨?_, fun ⟨hS, h, ho⟩ => ?_⟩,
    fun X => ?_, fun t X => valuation_identity_identity_lift t (submodule_membership_valuation.finsetInclusion.app _ X), fun t X => valuation_identity_identity_matrix t (submodule_membership_valuation.finsetInclusion.app _ X)⟩
  · rintro ⟨X, rfl⟩
    exact ⟨submodule_membership_valuation.range_inclusion_app.le ⟨X, rfl⟩, valuation_identity_eq_low.ge.trans (valuationIdentityLabelSpaceGeometry.monotone bot_le),
      (valuationIdentityLabelSpaceGeometry.monotone le_top).trans valuation_identity_identity_monotone.le⟩
  · obtain ⟨X, rfl⟩ := space_ne_zero h ho
    obtain ⟨Y, rfl⟩ := submodule_membership_valuation.range_inclusion_app.ge (show X ∈ {X | valuationIdentityLabelSpaceGeometry X ∈ T.C ι} from hS)
    exact ⟨Y, rfl⟩
  · rw [ClosedSubmoduleSystem.localRank, ← low, ← valuation_identity_eq_low]
    exact congrArg ENNReal.toReal (rel_eq_submodule_membership _ _).symm

theorem Lift.above_eq_matrix (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = q • (1 : Matrix Unit Unit ℤ) := by ext; simp
  rw [e, ← l.sub_eq_cast_succ]
  exact l.map _ ⊤

theorem lift_in_proof_lift (h : T.SubmoduleSystemSubConditionClosedSubmoduleSystem) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := exists_lift_impl T
  obtain ⟨N, ⟨B⟩⟩ := FiniteMassSubmoduleSystem.exists_non_zero_divisors_ne_zero l.M fun q hq => by
    have g_eq_inl : Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit) = ⊤ := l.above.injective <| by
      rw [l.above_eq_matrix, h _ ClosedSubmoduleSystem.h_ss_identity_mem q hq, l.sub_eq_cast_succ, sup_eq_left.2 low_bound]
    have e := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit)
    rw [g_eq_inl, top_inf_eq, left_eq_add] at e
    exact (FiniteMassSubmoduleSystem.eq_of_le_of_rank_ge bot_le (e.trans FiniteMassSubmoduleSystem.rank_bot.symm).le).symm
  exact ⟨l.isTranscendenceBasisInProof B⟩

theorem lift_z_mod (P : ℕ) [hP : Fact P.Prime] (h : T.SubmoduleSystemSubCondition P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := exists_lift_impl T
  obtain ⟨N, ⟨B⟩⟩ := FiniteMassSubmoduleSystem.exists_z_mod_app_sub_matrix_distrib_s_mul_data l.M P <| l.above.injective <| by
    rw [l.above_eq_matrix, h _ ClosedSubmoduleSystem.h_ss_identity_mem P (Int.natCast_ne_zero.2 hP.out.ne_zero), padicValInt_self, Nat.cast_one,
      l.above_eq_low, sup_idem]
  exact ⟨l.isTranscendenceBasisInProof B⟩
end ToOrderEmbeddingOfMapLEIffTheory

end ArithmeticProofFramework
