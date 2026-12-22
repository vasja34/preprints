-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SMembership
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem smul_eq_matrix [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) := by
  unfold smul
  congr!
theorem smul_iff {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp only [smul, spec_iff_top, act_identity, arithmetic_action_eq_eval]
theorem smul_le_s (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun _ hy =>
  let ⟨_, hx, e⟩ := smul_iff.1 hy
  e ▸ S.1.smul_mem q hx
theorem smul_identity_step_rank_integrals (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q := sub_direct_sum_submodules _ S S'
theorem smul_eq_s (S : M.Sub ι) : S.smul 1 = S := by classical rw [smul_eq_matrix, one_smul, matrix_eq_s]
theorem smul_identity_smul (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p := by
  classical simp only [smul_eq_matrix, h_identity, Matrix.smul_mul, Matrix.one_mul, smul_smul]
theorem smul_identity_matrix (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t := by
  classical simp only [smul_eq_matrix, h_identity, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
theorem direct_sum_submodules_eq_smul (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.directSum B).smul q = (S.smul q).directSum (B.smul q) := by
  classical
  rw [smul_eq_matrix, smul_eq_matrix, smul_eq_matrix, ← direct_sum_map_blocks, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
theorem smul_identity_scalar_submodule_maps (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine a_eq_b fun y => ?_
  simp only [smul_iff, aeval_mem_submodule_fix_sub]
  refine ⟨fun ⟨x, hx, e⟩ i => ⟨_, hx i, e ▸ rfl⟩, fun h => ?_⟩
  choose x hx e using h
  exact ⟨fun i => x i (), hx, funext fun i => congrFun (e i) ()⟩
theorem comap_submodule_eq_smul [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ comap (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.comap t).smul q = S.smul q ⊓ (B.smul q).comap t := by
  refine a_eq_b fun y => ?_
  simp only [smul_iff, iff_iff, submodule_system_iff_arithmetic_action]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, _, hx', (map_smul _ _ _).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, b, hb, e⟩
    have : arithmeticAction M.W t x - b ∈ (⊥ : M.Sub κ).1 := h ▸ iff_iff.2
      ⟨Submodule.sub_mem_sup ⟨x, hx, rfl⟩ hb, submodule_system_iff_arithmetic_action.2 (sub_iff_s_identity.2 (by
        rw [act_identity, arithmetic_action_eq_eval, smul_sub, e, map_smul, sub_self]))⟩
    exact ⟨x, ⟨hx, sub_eq_zero.1 (sub_iff_s_identity.1 this) ▸ hb⟩, rfl⟩
theorem s_le_smul {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => add_iff_s_identity.2
    ⟨_, smul_iff.2 ⟨_, S.1.smul_mem a hx, rfl⟩, _, smul_iff.2 ⟨_, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end SubmoduleSystem.Sub

namespace ClosedSubmoduleSystem
open SubmoduleSystem.Sub
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem smul_membership (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.map_mem_C _ S hS
theorem smul_identity (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.scale t (S.smul q) = (T.scale t S).smul q := map_matrix_eq_units t _ hS

variable (T q t) in
structure LocSubmoduleConditionScalarSubmoduleMaps (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.scale t S

namespace LocSubmoduleConditionScalarSubmoduleMaps
theorem finrank_eq_submodule (h : T.LocSubmoduleConditionScalarSubmoduleMaps q t S) (s : ℝ) : T.LocSubmoduleConditionScalarSubmoduleMaps q t (T.scale s S) :=
  ⟨T.scale_mem_C s S h.mem, by rw [← smul_identity s q h.mem, h.eq, ← single_eq_mul _ _ h.mem, ← single_eq_mul _ _ h.mem, add_comm]⟩
theorem submodule_eq_top (h : T.LocSubmoduleConditionScalarSubmoduleMaps q t S) (h' : T.LocSubmoduleConditionScalarSubmoduleMaps q t S') : T.LocSubmoduleConditionScalarSubmoduleMaps q t (S ⊔ S') :=
  ⟨(T.C ι).sup_mem h.mem h'.mem, by rw [smul_identity_step_rank_integrals, h.eq, h'.eq, sup_mem_hs_eq t h.mem h'.mem]⟩
theorem map (h : T.LocSubmoduleConditionScalarSubmoduleMaps q t S) (g : Matrix κ ι ℤ) : T.LocSubmoduleConditionScalarSubmoduleMaps q t (S.map g) :=
  ⟨T.map_mem_C g S h.mem, by rw [smul_identity_matrix, h.eq, map_matrix_eq_units t g h.mem]⟩
theorem specialize_direct_sum (h : T.LocSubmoduleConditionScalarSubmoduleMaps q t S) {B : T.Sub κ} (h' : T.LocSubmoduleConditionScalarSubmoduleMaps q t B) : T.LocSubmoduleConditionScalarSubmoduleMaps q t (S.directSum B) :=
  ⟨T.directSum_mem_C S h.mem B h'.mem, by rw [direct_sum_submodules_eq_smul, h.eq, h'.eq, direct_sum_submodules_identity_range_gt_rel t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.LocSubmoduleConditionScalarSubmoduleMaps q t U) (ι : Type) [Fintype ι] : T.LocSubmoduleConditionScalarSubmoduleMaps q t (U.pow ι) :=
  ⟨comap_linear_map h.mem, by rw [SubmoduleSystem.Sub.smul_identity_scalar_submodule_maps, h.eq, univ_identity_sup_identity_eq t h.mem]⟩

variable (ho : T.LocSubmoduleConditionScalarSubmoduleMaps q t T.o)
include ho
theorem comap_submodule_eq_bot_scalar_submodule_maps [DecidableEq ι] (h : T.LocSubmoduleConditionScalarSubmoduleMaps q t S) : S ⊓ SubmoduleSystem.Sub.comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (s_bound (T.inf_comap_mem_C _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hB := (ho.pow ι).finrank_eq_submodule φ
  have hS := h.submodule_eq_top hB
  have e := T.rel_identity_enn_real (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.scale φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← smul_eq_matrix, ← smul_eq_matrix, hB.eq, hS.eq, rel_eq_enn_real t hS.mem hB.mem] at e
  have fin := rel_distinct_s_membership (isom_mem φ h.mem) (h_s_tendsto_mem φ (T.pow_mem ι))
  have e₀ := (ENNReal.add_right_inj fin).1 ((add_zero _).trans e)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict e₀.symm).trans le_sup_right)
theorem comap_submodule_direct_sum_submodules (h : T.LocSubmoduleConditionScalarSubmoduleMaps q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.LocSubmoduleConditionScalarSubmoduleMaps q t B) :
    T.LocSubmoduleConditionScalarSubmoduleMaps q t (S ⊓ B.comap g) := by
  classical
  exact ⟨T.inf_comap_mem_C g S h.mem B h'.mem, by
    rw [comap_submodule_eq_smul g (ho.comap_submodule_eq_bot_scalar_submodule_maps ((h.map g).submodule_eq_top h')), h.eq, h'.eq, comap_submodule_identity_range_gt_rel t g h.mem h'.mem]⟩
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.LocSubmoduleConditionScalarSubmoduleMaps q t (U a)) (e : GenDirectSumSubmodulesMatrixSubCases ℤ A ι) :
    T.LocSubmoduleConditionScalarSubmoduleMaps q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | specialize_direct_sum _ _ ih ih' => exact ih.specialize_direct_sum ih'
  | map g _ _ ih => exact ih.map g
  | elimFromRows g _ _ ih ih' => exact ho.comap_submodule_direct_sum_submodules ih g ih'
theorem le_antisymm_gen {A : Type} {U : A → T.Sub Unit} (gen : T.toLatticeSystem.GeneralPositionImpl U) (hU : ∀ a, T.LocSubmoduleConditionScalarSubmoduleMaps q t (U a))
    (hS : S ∈ T.L ι) : T.LocSubmoduleConditionScalarSubmoduleMaps q t S := by
  have hC := T.L_le_C ι hS
  refine ⟨hC, le_antisymm ?_ ?_⟩
  all_goals
    refine T.a_le_b_rel_inf_comm fun ε hε => ?_
    obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
    have hE := ho.eval hU e
    refine (T.rel_bound_trans _ ((e.eval U).smul q) _).trans (le_trans (add_le_add ?_ ?_) he.le)
  · exact T.rel_bound_finite_mass_submodule_system _ _ _
  · rw [hE.eq, rel_eq_enn_real t hE.mem hC]
  · rw [hE.eq, rel_eq_enn_real t hC hE.mem]
  · exact T.rel_bound_finite_mass_submodule_system _ _ _
theorem smul_gen {A : Type} {U : A → T.Sub Unit} (gen : T.toLatticeSystem.GeneralPositionImpl U) (hU : ∀ a, T.LocSubmoduleConditionScalarSubmoduleMaps q t (U a))
    (hS : S ∈ T.C ι) : T.LocSubmoduleConditionScalarSubmoduleMaps q t S := by
  have hw : ∀ φ, (T.subInProof φ S).smul q = T.scale t (T.subInProof φ S) := fun φ => (ho.le_antisymm_gen gen hU (isom_mem φ hS)).eq
  have hq := smul_membership q hS
  have ht := T.scale_mem_C t S hS
  refine ⟨hS, le_antisymm (s_bound hq ht fun φ => ?_) (s_bound ht hq fun φ => ?_)⟩
  · rw [subInProof, T.scale_sup_scale t φ S hS, ← subInProof, ← hw]
    exact mono_identity _ (is_admissible_refl_le _ S)
  · refine ((monotone_in_proof t hS (sub_le_sup_left_mem φ hS)).2 (is_admissible_refl_le φ S)).trans ?_
    rw [← hw, subInProof, smul_identity_step_rank_integrals]
    exact sup_le_sup_left (smul_le_s _ _) _
end LocSubmoduleConditionScalarSubmoduleMaps

theorem tendsto_gt_rel_scalar_submodule_maps (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.scale k S) (T.scale φ (T.o.pow ι))) atTop (𝓝 0) := by
  have h := (T.tails _ (isom_mem 0 hS)).comp
    (tendsto_atTop_add_const_right _ (-φ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun k => ?_
  refine le_trans ?_ le_self_add
  rw [show φ = k + -(k + -φ) by ring, single_eq_mul _ _ h_ss_identity_mem, rel_eq_enn_real _ hS (T.scale_mem_C _ _ h_ss_identity_mem)]
  simpa using T.rel_bound_enn_real (is_admissible_refl_le 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.scale 1 S)
include h
theorem smul_identity_scale (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.scale k S := by
  induction k with
  | zero => rw [pow_zero, SubmoduleSystem.Sub.smul_eq_s, Nat.cast_zero, s_identity hS]
  | succ k ih => rw [pow_succ', SubmoduleSystem.Sub.smul_identity_smul, ih, h _ (T.scale_mem_C _ S hS), ← single_eq_mul _ _ hS, Nat.cast_succ, add_comm]
theorem smul_eq_s_scalar_submodule_maps (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (smul_le_s q S) (s_bound hS (smul_membership q hS) fun φ => T.strict (le_zero_iff.1 ?_))
  refine ge_of_tendsto' (tendsto_gt_rel_scalar_submodule_maps hS φ) fun k => ?_
  have e := s_le_smul (hq.pow_right (n := k)) S
  rw [smul_identity_scale h hS] at e
  refine (T.rel_bound_enn_real e _).trans ((T.rel_bound_ideal_mv_power_series _ _ _ _).trans ?_)
  rw [T.rel_eq_zero_rel_identity, zero_add]
theorem padic_val_int_dvd_hq (hℓ : ℓ.Prime) : T.SubmoduleSystemSubCondition ℓ := fun {ι} _ _ S hS q hq => by
  have := Fact.mk hℓ
  obtain ⟨q', e⟩ := padicValInt_dvd (p := ℓ) q
  have hq' : IsCoprime q' ℓ := ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 fun ⟨c, hc⟩ => by
    have : (ℓ : ℤ) ^ (padicValInt ℓ q + 1) ∣ q := ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← e]⟩
    simpa [hq] using (padicValInt_dvd_iff _ q).1 this).symm
  rw [← smul_eq_matrix, ← smul_identity_scale h hS]
  nth_rw 1 [e]
  rw [SubmoduleSystem.Sub.smul_identity_smul, smul_eq_s_scalar_submodule_maps h hq' hS]
end Prime
end ClosedSubmoduleSystem

end ArithmeticProofFramework
