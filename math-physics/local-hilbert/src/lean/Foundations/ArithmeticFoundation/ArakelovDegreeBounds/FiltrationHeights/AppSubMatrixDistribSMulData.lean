-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.GenClosure
import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubBound
import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
section Over
variable (M : FiniteMassSubmoduleSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toSubmoduleSystem.InrInlConditionKillScalar (DistribSMul.toLinearMap R M.W s))
private def subalgebraEndAppSubMatrixDistribSMulData (s : S) : M.toSubmoduleSystem.subalgebraEnd := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem submodule_system_eq_arithmetic_action {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (x : ι → M.W) :
    SubmoduleSystem.linearMapProj (t.map (subalgebraEndAppSubMatrixDistribSMulData M h)) x = arithmeticAction M.W t x := funext fun k => SubmoduleSystem.sum_identity_kill_scalar _ x k
private theorem restrict_map_impl {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (A : Submodule S (ι → M.W)) :
    (A.map (arithmeticAction M.W t)).restrictScalars R = (A.restrictScalars R).map (SubmoduleSystem.linearMapProj (t.map (subalgebraEndAppSubMatrixDistribSMulData M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, submodule_system_eq_arithmetic_action]
omit [SMulCommClass S R M.W] in
private theorem restrict_scalars_identity_app_sub_matrix_distrib_s_mul_data {ι : Type} (A B : Submodule S (ι → M.W)) :
    (A ⊔ B).restrictScalars R = A.restrictScalars R ⊔ B.restrictScalars R := Submodule.restrictScalars_sup R A B
private theorem comap_eq_restrict_scalars_app_sub_matrix_distrib_s_mul_data {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (B : Submodule S (κ → M.W)) :
    (B.comap (arithmeticAction M.W t)).restrictScalars R = (B.restrictScalars R).comap (SubmoduleSystem.linearMapProj (t.map (subalgebraEndAppSubMatrixDistribSMulData M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, submodule_system_eq_arithmetic_action]
include h in
theorem restrict_scalars_gt : SubmoduleBotMemInfMemBotMemData S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := M.bot_mem ι
  inf_mem hA hB := M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, Submodule.restrictScalars_sup]
    exact M.sup_mem hA hB
  map_mem t A hA := by
    rw [Set.mem_ofPred_eq, restrict_map_impl M h]
    exact SubmoduleSystem.mem_inr_iff_mem _ ⟨_, hA⟩
  aMemComap t B hB := by
    rw [Set.mem_ofPred_eq, comap_eq_restrict_scalars_app_sub_matrix_distrib_s_mul_data M h]
    exact SubmoduleSystem.comap_membership_kill_scalar _ ⟨_, hB⟩
def submoduleSystemAppSubMatrixDistribSMulData : SubmoduleSystem.{u} S := SubmoduleSystem.subringLinearMap M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (restrict_scalars_gt M h)
def subAppSubMatrixDistribSMulData {ι : Type} (A : (submoduleSystemAppSubMatrixDistribSMulData M h).Sub ι) : M.Sub ι := 
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
theorem submodule_system_gt_rel_app_sub_matrix_distrib_s_mul_data : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem (submoduleSystemAppSubMatrixDistribSMulData M h) fun A B => M.rel (subAppSubMatrixDistribSMulData M h A) (subAppSubMatrixDistribSMulData M h B) where
  rel_eq_zero hAB := M.rel_eq_zero_of_le hAB
  hRelIdentity A B := M.rel_inf (subAppSubMatrixDistribSMulData M h A) (subAppSubMatrixDistribSMulData M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    have e : subAppSubMatrixDistribSMulData M h (A.map t ⊔ B) = (subAppSubMatrixDistribSMulData M h A).subMatrix (t.map (subalgebraEndAppSubMatrixDistribSMulData M h)) ⊔ subAppSubMatrixDistribSMulData M h B :=
      Subtype.ext ((restrict_scalars_identity_app_sub_matrix_distrib_s_mul_data (S := S) M _ _).trans (congrArg (· ⊔ (subAppSubMatrixDistribSMulData M h B).1) (restrict_map_impl M h t A.1)))
    have e' : subAppSubMatrixDistribSMulData M h (B.comap t) = (subAppSubMatrixDistribSMulData M h B).subSubalgebraEnd (t.map (subalgebraEndAppSubMatrixDistribSMulData M h)) :=
      Subtype.ext (comap_eq_restrict_scalars_app_sub_matrix_distrib_s_mul_data M h t B.1)
    rw [e, e', M.toMeasuredSubmoduleSystem.rel_identity_over_valuation_condition]
private def submoduleSystemSubAppSubMatrixDistribSMulData {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) : (submoduleSystemAppSubMatrixDistribSMulData M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem b_bound_app_sub_matrix_distrib_s_mul_data {ι : Type} [Fintype ι] (f : M.toSubmoduleSystem.subalgebraEnd) {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ n, (A n).subRealValuedLattice f ≤ A n) (hB : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) :
    B.subRealValuedLattice f ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun n => (M.rel_bound_trans _ (A n) B).trans ?_))
  rw [add_comm, ← M.toMeasuredSubmoduleSystem.rel_identity (B.subRealValuedLattice f), M.toMeasuredSubmoduleSystem.rel_identity_to_measured_submodule_system]
  exact add_le_add le_rfl (M.toMeasuredSubmoduleSystem.rel_bound B ((SubmoduleSystem.Sub.galois_connection_sub f).le_u (hA n)))
theorem submodule_system_gt_rel_filtration_heights :
    StrictSubRelRelMapDataMeasuredSubmoduleSystem (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystemAppSubMatrixDistribSMulData M h) (fun A B => M.rel (subAppSubMatrixDistribSMulData M h A) (subAppSubMatrixDistribSMulData M h B)) (submodule_system_gt_rel_app_sub_matrix_distrib_s_mul_data M h)) where
  strict e := M.strict e
  complete := MeasuredSubmoduleSystem.cauchy_seq_tendsto_const_nhds fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.exists_lim_sig (fun n => subAppSubMatrixDistribSMulData M h (A n)) hA
    refine ⟨submoduleSystemSubAppSubMatrixDistribSMulData M h B fun s x hx => b_bound_app_sub_matrix_distrib_s_mul_data M (subalgebraEndAppSubMatrixDistribSMulData M h s) (fun n => ?_) hB ⟨x, hx, rfl⟩, hB⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (A n).1.smul_mem s hy
  fin := M.fin
def submoduleSystemRel : FiniteMassSubmoduleSystem.{u} S := FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystemAppSubMatrixDistribSMulData M h) (fun A B => M.rel (subAppSubMatrixDistribSMulData M h A) (subAppSubMatrixDistribSMulData M h B))
  (submodule_system_gt_rel_app_sub_matrix_distrib_s_mul_data M h)) (submodule_system_gt_rel_filtration_heights M h)
end Over

structure AppSubMatrixDistribSMulData (M : FiniteMassSubmoduleSystem.{u} R) (N : FiniteMassSubmoduleSystem.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  hSubGt : ∀ ι [Fintype ι] A, rank (app ι A) = rank A
  kroneckerMapApplyOneApplyEq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  hAppIdentity : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.comap t) = (app κ B).comap (t.map (algebraMap R S))
section Fractions
variable (M : FiniteMassSubmoduleSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R} (hq : IsUnit (algebraMap R S q))
  (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem iff_algebra_map_smul_mul_comm {V : Type u} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q, ← algebraMap_smul S r, ← e, mul_comm, mul_smul, hq.smul_left_cancel]
private theorem distrib_s_mul_to_linear_map : M.toSubmoduleSystem.InrInlConditionKillScalar (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨_, (SubmoduleSystem.Sub.comap (Matrix.of fun _ : Unit => Sum.elim (fun _ : Unit => -r) fun _ : Unit => q)
    (⊥ : M.Sub Unit)).2, fun x => ?_⟩
  rw [SubmoduleSystem.Sub.submodule_system_iff_arithmetic_action, SubmoduleSystem.Sub.sub_iff_s_identity, DistribSMul.toLinearMap_apply, iff_algebra_map_smul_mul_comm hq e]
  simp [funext_iff, arithmetic_action_eq_sum, neg_add_eq_zero, @eq_comm _ (r • _)]
private theorem ker_submodule_system_mem {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) : s • x ∈ A.1 := by
  classical
  have ker : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (q • (1 : Matrix ι ι R)) ⊥ = ⊥ := bot_unique fun y hy => by
    have := SubmoduleSystem.Sub.sub_iff_s_identity.1 (SubmoduleSystem.Sub.submodule_system_iff_arithmetic_action.1 hy)
    rw [act_identity, arithmetic_action_eq_eval, ← algebraMap_smul S q, ← smul_zero (algebraMap R S q), hq.smul_left_cancel] at this
    exact SubmoduleSystem.Sub.sub_iff_s_identity.2 this
  have g_eq_inl : A.map (q • (1 : Matrix ι ι R)) = A :=
    eq_of_le_of_rank_ge ((SubmoduleSystem.Sub.matrix_le_s q 1 A).trans (SubmoduleSystem.Sub.matrix_eq_s A).le) (sub_inf_bot_eq ker A).ge
  obtain ⟨a, ha, singleIdentity⟩ := SubmoduleSystem.Sub.spec_iff_top.1 (g_eq_inl.ge (A.1.smul_mem r hx))
  rw [act_identity, arithmetic_action_eq_eval, ← iff_algebra_map_smul_mul_comm hq e] at singleIdentity
  exact singleIdentity ▸ ha
end Fractions
private theorem exists_distrib_s_mul_to_linear_map (M : FiniteMassSubmoduleSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : FiniteMassSubmoduleSystem.{u} S, Nonempty (AppSubMatrixDistribSMulData M N) := by
  choose r q hq e using hf
  have h : ∀ s : S, M.toSubmoduleSystem.InrInlConditionKillScalar (DistribSMul.toLinearMap R M.W s) := fun s => distrib_s_mul_to_linear_map M (hq s) (e s)
  have hMatrixAppSubMatrixDistribSMulData : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → M.W),
      arithmeticAction M.W (t.map (algebraMap R S)) x = arithmeticAction M.W t x := fun t x => funext fun k => by simp [arithmetic_action_eq_sum]
  refine ⟨submoduleSystemRel M h, ⟨⟨fun ι _ =>
    { toFun A := submoduleSystemSubAppSubMatrixDistribSMulData M h A fun s _ => ker_submodule_system_mem M (hq s) (e s) A
      invFun := subAppSubMatrixDistribSMulData M h
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }, fun _ _ _ => rfl,
    fun t A => SubmoduleSystem.Sub.ext fun y => ?_, fun t A => SubmoduleSystem.Sub.ext fun x => ?_⟩⟩⟩
  · exact exists_congr fun x => and_congr_right' (by rw [← hMatrixAppSubMatrixDistribSMulData t x]; rfl)
  · exact iff_of_eq (congrArg (· ∈ A.1) (hMatrixAppSubMatrixDistribSMulData t x).symm)
private theorem exists_matrix_identity_arithmetic_action (M : FiniteMassSubmoduleSystem.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, SubmoduleSystem.Sub.comap (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} S, Nonempty (AppSubMatrixDistribSMulData M N) := by
  have matrixIdentityAppSubMatrixDistribSMulData : ∀ (q : R) (x : Unit → M.W), arithmeticAction M.W (Matrix.of fun _ _ : Unit => q) x = fun _ => q • x () :=
    fun q x => funext fun _ => by simp [arithmetic_action_eq_sum]
  have unit : ∀ q : P, IsUnit (algebraMap R (Module.End R M.W) q) := fun q => by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · refine congrFun (SubmoduleSystem.Sub.sub_iff_s_identity.1 ((h q q.2).le (SubmoduleSystem.Sub.submodule_system_iff_arithmetic_action.2 (SubmoduleSystem.Sub.sub_iff_s_identity.2 ?_) :
        (fun _ : Unit => w) ∈ _))) ()
      rw [matrixIdentityAppSubMatrixDistribSMulData]
      exact funext fun _ => hw
    · have g_eq_inl := eq_of_le_of_rank_ge le_top (sub_inf_bot_eq (h q q.2) ⊤).ge
      obtain ⟨x, -, ex⟩ := SubmoduleSystem.Sub.spec_iff_top.1 (g_eq_inl.ge (SubmoduleSystem.Sub.x_mem_sub fun _ => w))
      rw [matrixIdentityAppSubMatrixDistribSMulData] at ex
      exact ⟨x (), congrFun ex ()⟩
  have : IsLocalizedModule P (LinearMap.id : M.W →ₗ[R] M.W) :=
    ⟨unit, fun y => ⟨(y, 1), one_smul _ y⟩, fun e => ⟨1, congrArg _ e⟩⟩
  let _ : Module S M.W := IsLocalizedModule.module P LinearMap.id
  have : IsScalarTower R S M.W := IsLocalizedModule.isScalarTower_module P LinearMap.id
  refine exists_distrib_s_mul_to_linear_map M fun s => ?_
  obtain ⟨x, e⟩ := IsLocalization.surj P s
  exact ⟨x.1, x.2, IsLocalization.map_units S x.2, e⟩
private theorem exists_kill_submodule_system (M : FiniteMassSubmoduleSystem.{u} R) (q : R) (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : SubmoduleSystem.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} S, Nonempty (AppSubMatrixDistribSMulData M N) := by
  have kill : ∀ w : M.W, q • w = 0 := fun w => by
    simpa [arithmetic_action_eq_sum] using congrFun (SubmoduleSystem.Sub.sub_iff_s_identity.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
  have ker : RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (Module.End R M.W)) := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r hr
    exact LinearMap.ext fun w => (mul_smul q c w).trans (kill _)
  let ψ : S →+* Module.End R M.W := (algebraMap R S).liftOfSurjective hs ⟨_, ker⟩
  have hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R _ r := (algebraMap R S).liftOfSurjective_comp_apply hs ⟨_, ker⟩
  let _ : Module S M.W := Module.compHom M.W ψ
  have : IsScalarTower R S M.W := ⟨fun r s w => by
    change ψ (r • s) w = r • ψ s w
    rw [Algebra.smul_def, map_mul, hψ]
    rfl⟩
  refine exists_distrib_s_mul_to_linear_map M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩
theorem exists_non_zero_divisors_ne_zero (M : FiniteMassSubmoduleSystem.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → SubmoduleSystem.Sub.comap (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} ℚ, Nonempty (AppSubMatrixDistribSMulData M N) :=
  exists_matrix_identity_arithmetic_action M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)
theorem exists_z_mod_app_sub_matrix_distrib_s_mul_data (M : FiniteMassSubmoduleSystem.{u} ℤ) (n : ℕ)
    (h : SubmoduleSystem.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} (ZMod n), Nonempty (AppSubMatrixDistribSMulData M N) :=
  exists_kill_submodule_system M n (ZMod.ringHom_surjective _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 hr) h
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
