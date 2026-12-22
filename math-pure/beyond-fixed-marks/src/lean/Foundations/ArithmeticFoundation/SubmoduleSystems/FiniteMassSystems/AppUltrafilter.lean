-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.UltrafilterSubmoduleSystemProduct
import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.SymPartialSups
import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.SubForallCongrGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
structure UltrafilterSubmoduleSystemProduct {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteMassSubmoduleSystem.{u} R) (N : FiniteMassSubmoduleSystem.{u} R) where
  hom : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Hom N.toSubmoduleSystem
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  hSubGt : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → rank (M := N) (hom.app ι A) = ultralimit 𝒰 fun i => rank (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).mass ≤ C
theorem exists_lim_univ {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteMassSubmoduleSystem.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).mass ≤ C) : ∃ N, Nonempty (UltrafilterSubmoduleSystemProduct 𝒰 M N) := by
  obtain ⟨N, φ, hs, lim⟩ := UltrafilterLeNhdsLimTheory.surjective_eq_rel 𝒰 (fun i => (M i).toMeasuredSubmoduleSystem)
    ⟨fun _ => Set.univ, fun _ => univ_mem, fun i _ => (M i).complete⟩
  have hSubAppUltrafilter : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι),
      Tendsto (fun i => (M i).rel (S i) ⊥) 𝒰 (𝓝 (N.rel (φ.app ι (SubmoduleSystem.productSubmodulesSub S)) ⊥)) := fun ι _ S => by
    simpa only [SubmoduleSystem.sub_eq_bot_product_submodules, φ.app_eq_bot, Pi.bot_apply] using lim ι S ⊥
  have fin : N.rel (⊤ : N.toSubmoduleSystem.Sub Unit) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [← φ.app_eq_top, ← SubmoduleSystem.sub_eq_top_product_submodules]
    exact le_of_tendsto (hSubAppUltrafilter Unit ⊤) (h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).ge.trans (ENNReal.ofReal_le_ofReal hi))
  refine ⟨⟨N, fin⟩, ⟨φ, hs, fun ι _ S A hA => ?_, C, h⟩⟩
  obtain rfl : A = SubmoduleSystem.productSubmodulesSub S := SubmoduleSystem.Sub.ext fun x => (hA x).trans SubmoduleSystem.iff_submodule_mem_i_inf_product_submodules.symm
  exact (sub_eq_zero_abs_nonpos_iff_gt ((ENNReal.tendsto_toReal (rel_distinct (M := ⟨N, fin⟩) _ _)).comp (hSubAppUltrafilter ι S))).symm
theorem sub_gt {I : Type} (𝒰 : Ultrafilter I) (M : I → FiniteMassSubmoduleSystem.{u} R) (C : ℝ) (h : ∀ i, (M i).mass ≤ C) :
    ∃ N, Nonempty (UltrafilterSubmoduleSystemProduct 𝒰 M N) := exists_lim_univ 𝒰 M C (.of_forall h)
theorem surjective_gt_rel {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSubmoduleSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Hom N.toSubmoduleSystem), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SubmoduleSystem.productSubmodulesSub S)) (φ.app ι (SubmoduleSystem.productSubmodulesSub T)))) :=
  let ⟨s, hs, empty⟩ := hc
  UltrafilterLeNhdsLimTheory.surjective_eq_rel 𝒰 M ⟨s, hs, fun _ hi => absurd (empty ▸ Set.mem_iInter.2 hi) (Set.notMem_empty _)⟩
theorem tendsto_iff_app_ultrafilter {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSubmoduleSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Hom N.toSubmoduleSystem), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) (A B : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hs, h⟩ := surjective_gt_rel 𝒰 M hc
  refine ⟨N, φ, hs, fun ι _ S T A B hA hB => ?_⟩
  rw [show A = SubmoduleSystem.productSubmodulesSub S from SubmoduleSystem.Sub.ext fun x => (hA x).trans SubmoduleSystem.iff_submodule_mem_i_inf_product_submodules.symm,
    show B = SubmoduleSystem.productSubmodulesSub T from SubmoduleSystem.Sub.ext fun x => (hB x).trans SubmoduleSystem.iff_submodule_mem_i_inf_product_submodules.symm]
  exact h ι S T

namespace UltrafilterSubmoduleSystemProduct
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{u} R} {N : FiniteMassSubmoduleSystem.{u} R} (U : UltrafilterSubmoduleSystemProduct 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def idealInclusion (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (SubmoduleSystem.productSubmodulesSub S)
theorem ideal_inclusion_identity_subring_ideal_inclusion (S : ∀ i, (M i).Sub ι) : rank (U.idealInclusion S) = ultralimit 𝒰 fun i => rank (S i) :=
  U.hSubGt ι S _ fun _ => SubmoduleSystem.iff_submodule_mem_i_inf_product_submodules
theorem surjective_comap : Function.Surjective (U.idealInclusion : (∀ i, (M i).Sub ι) → N.Sub ι) :=
  (U.surj ι).comp SubmoduleSystem.bijective_sub.2
theorem ideal_inclusion_identity_ideal_inclusion (S T : ∀ i, (M i).Sub ι) : U.idealInclusion (S ⊓ T) = U.idealInclusion S ⊓ U.idealInclusion T :=
  (congrArg _ (SubmoduleSystem.map_inf_sub_eq S T)).trans (U.hom.app_identity _ _)
theorem ideal_inclusion_identity (S T : ∀ i, (M i).Sub ι) : U.idealInclusion (S ⊔ T) = U.idealInclusion S ⊔ U.idealInclusion T :=
  (congrArg _ (SubmoduleSystem.map_sup_sub_eq S T)).trans (U.hom.app_sup _ _)
theorem ideal_inclusion_eq_top : U.idealInclusion (⊤ : ∀ i, (M i).Sub ι) = ⊤ := (congrArg _ SubmoduleSystem.sub_eq_top_product_submodules).trans U.hom.app_eq_top
theorem cls_eq_bot : U.idealInclusion (⊥ : ∀ i, (M i).Sub ι) = ⊥ := (congrArg _ SubmoduleSystem.sub_eq_bot_product_submodules).trans U.hom.app_eq_bot
theorem ideal_inclusion_identity_matrix (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) : U.idealInclusion (fun i => (S i).map t) = (U.idealInclusion S).map t :=
  (congrArg _ (SubmoduleSystem.sub_theore_gt t S)).trans (U.hom.app_map _ _)
theorem ideal_inclusion_identity_submodule_system (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.idealInclusion (fun i => (S i).comap t) = (U.idealInclusion S).comap t :=
  (congrArg _ (SubmoduleSystem.comap_submodule_identity_measured_systems t S)).trans (U.hom.app_comap _ _)
theorem ideal_inclusion_identity_app_ultrafilter (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.idealInclusion (fun i => (S i).directSum (T i)) = (U.idealInclusion S).directSum (U.idealInclusion T) := by
  simp only [SubmoduleSystem.Sub.direct_sum_submodules_eq_comap, ← ideal_inclusion_identity_submodule_system, ← ideal_inclusion_identity_ideal_inclusion]; rfl
theorem ideal_inclusion_identity_unit (S : ∀ i, (M i).Sub Unit) : U.idealInclusion (fun i => (S i).pow ι) = (U.idealInclusion S).pow ι :=
  (congrArg _ (UltrafilterLeNhdsLimTheory.sub_forall_congr_gt S)).trans (U.hom.app_identity_measured_systems _)
include U in
theorem filter_le_c_app_ultrafilter (ι : Type) [Fintype ι] : ∃ C, ∀ᶠ i in (𝒰 : Filter I), ArithmeticProofFramework.totalRank ((M i).Sub ι) ≤ C := by
  obtain ⟨C, h⟩ := U.bdd
  exact ⟨Fintype.card ι * C, h.mono fun i hi => by rw [sub_eq_card_bot_lt_step]; gcongr⟩
def subAppUltrafilter (ι : Type) [Fintype ι] : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.idealInclusion, map_sup' := U.ideal_inclusion_identity, map_inf' := U.ideal_inclusion_identity_ideal_inclusion }
  surj := U.surjective_comap
  hClsEqTendstoGt := U.ideal_inclusion_identity_subring_ideal_inclusion
  bdd := U.filter_le_c_app_ultrafilter ι
@[simp] theorem cls_eq_ideal_inclusion (S : ∀ i, (M i).Sub ι) : (U.subAppUltrafilter ι).cls S = U.idealInclusion S := rfl
theorem monotone_ideal_inclusion : Monotone (U.idealInclusion (ι := ι)) := OrderHomClass.mono (U.subAppUltrafilter ι).cls
theorem cls_identity {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.idealInclusion S = U.idealInclusion T :=
  (U.subAppUltrafilter ι).cls_identity h
include U in
theorem tendsto_gt_lam_app_ultrafilter : Tendsto (fun i => (M i).mass) 𝒰 (𝓝 N.mass) := (U.subAppUltrafilter Unit).tendsto_gt_lam_app_ultrafilter
end UltrafilterSubmoduleSystemProduct
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
