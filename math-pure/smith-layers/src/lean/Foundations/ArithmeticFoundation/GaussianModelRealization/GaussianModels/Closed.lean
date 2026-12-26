-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.BinaryGaussianModel
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
import ArithmeticFoundation.GaussianModelRealization.GaussianModels.SublatticeBotTopIciData
import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm
import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0


universe u

variable {R : Type} [CommRing R]

structure SubmoduleSystem.ClosedImpl {M : SubmoduleSystem.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.comap t ∈ 𝒲 ι
theorem SubmoduleSystem.submodule_system_gt {M : SubmoduleSystem.{u} R} (𝒰 : Set (M.Sub Unit)) : SubmoduleSystem.ClosedImpl fun ι _ => {S | SubmoduleSystem.GeneratedBy 𝒰 ι S} :=
  ⟨fun ι _ => .bot ι, fun _ hA _ hB => .inf hA hB, fun _ hA _ hB => .sup hA hB, fun t _ h => .map t h,
    fun t _ h => .comap t h⟩
theorem FiniteMassSubmoduleSystem.submodule_system_gt_closed {M : FiniteMassSubmoduleSystem.{u} R} (𝒰 : Set (M.Sub Unit)) : SubmoduleSystem.ClosedImpl fun ι _ => M.genClosure 𝒰 ι := by
  have lift : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.genClosure 𝒰 ι ↔ ∃ B, (M.genGenClosure 𝒰).app ι B = A :=
    (M.range_iff_gen_eq_univ 𝒰).symm
  refine ⟨fun ι _ => lift.2 ⟨⊥, SubmoduleSystem.Hom.app_eq_bot _⟩, fun _ hA _ hB => ?_, fun _ hA _ hB => ?_, fun t _ hA => ?_,
    fun t _ hA => ?_⟩ <;> obtain ⟨A, rfl⟩ := lift.1 hA
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, SubmoduleSystem.Hom.app_identity _ A B⟩
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, SubmoduleSystem.Hom.app_sup _ A B⟩
  · exact lift.2 ⟨_, SubmoduleSystem.Hom.app_map _ t A⟩
  · exact lift.2 ⟨_, SubmoduleSystem.Hom.app_comap _ t A⟩

namespace SubmoduleSystem.ClosedImpl
variable {M : SubmoduleSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubmoduleSystem.ClosedImpl 𝒲)
include c
private theorem top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
private theorem product_submodules {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι} (h : ∀ j, A j ∈ 𝒲 ι) :
    SubmoduleSystem.Sub.pi A ∈ 𝒲 (ι × J) := by
  rw [SubmoduleSystem.Sub.sub_eq_univ]
  exact Finset.inf_induction (c.top _) c.inf fun j _ => c.comap _ _ (h j)
private def iffLinearIndependentSubmodule : Sublattice (M.Sub Unit) := ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end SubmoduleSystem.ClosedImpl

namespace SubmoduleSystem.Sub
variable {M : SubmoduleSystem.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem iff_and_congr_swap {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr submodule_system_iff (submodule_system_iff_arithmetic_action.trans ?_)
  rw [arithmetic_action_identity_s_identity Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact submodule_system_iff
open Classical in
theorem comap_submodule_identity_gaussian_models (S : M.Sub ι) (T : M.Sub κ) :
    T.rectProd S = (S.rectProd T).comap fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 :=
  a_eq_b fun x => by
    refine Iff.trans ?_ submodule_system_iff_arithmetic_action.symm
    rw [arithmetic_action_identity_s_identity Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact iff_and_congr_swap.trans (and_comm.trans (iff_and_congr_swap (x := fun k => x k.swap)).symm)
open Classical in
theorem single_identity_eq_comap_submodule (S : M.Sub ι) (U : M.Sub Unit) :
    S.rectProd U = (S ⊓ U.pow ι).comap fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 :=
  a_eq_b fun x => by
    refine Iff.trans ?_ submodule_system_iff_arithmetic_action.symm
    rw [arithmetic_action_identity_s_identity (fun i => (i, ())) _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact iff_and_congr_swap.trans (and_congr ⟨fun h => h (), fun h _ => h⟩ (aeval_mem_submodule_fix_sub (x := fun i => x (i, ()))).symm)

private theorem product_submodules_identity_closed (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (pi fun i => V i ⊓ U) = pi V ⊓ U.pow (Unit × κ) :=
  a_eq_b fun x => by
    simp only [iff_iff, submodule_system_iff, aeval_mem_submodule_fix_sub, forall_and, Prod.forall]
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩
end SubmoduleSystem.Sub

namespace FiniteMassSubmoduleSystem
variable {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem comap_submodule_sel (e : κ ≃ ι) (t : Matrix κ ι R) (h₁ : ∀ k, t k (e k) = 1)
    (h₀ : ∀ k i, i ≠ e k → t k i = 0) (X : M.Sub κ) : rank (M := M) (X.comap t) = rank X := by
  have g_eq_inl : (X.comap t).map t = X := SubmoduleSystem.Sub.a_eq_b fun y => by
    simp only [SubmoduleSystem.Sub.spec_iff_top, SubmoduleSystem.Sub.submodule_system_iff_arithmetic_action, arithmetic_action_identity_s_identity e t h₁ h₀]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa using hy, by simp⟩⟩
  have ker : X.comap t ⊓ SubmoduleSystem.Sub.comap t ⊥ = ⊥ := bot_unique fun x hx => SubmoduleSystem.Sub.sub_iff_s_identity.2 <| by
    have := SubmoduleSystem.Sub.sub_iff_s_identity.1 (SubmoduleSystem.Sub.submodule_system_iff_arithmetic_action.1 hx.2)
    rw [arithmetic_action_identity_s_identity e t h₁ h₀] at this
    exact funext fun i => by simpa using congrFun this (e.symm i)
  rw [rank_eq_rank_map_add_rank_inf_ker t, g_eq_inl, ker, rank_bot, add_zero]
open Classical in
private theorem single_identity_single_identity_condition (S : M.Sub ι) (T : M.Sub κ) : rank (M := M) (T.rectProd S) = rank (M := M) (S.rectProd T) := by
  rw [SubmoduleSystem.Sub.comap_submodule_identity_gaussian_models]
  exact comap_submodule_sel (Equiv.prodComm ι κ) _ (fun k => by simp) (fun k i h => ite_eq_right fun e => h (by simp [e])) _
open Classical in
private theorem single_identity_submodule_system (S : M.Sub ι) (U : M.Sub Unit) :
    rank (M := M) (S.rectProd U) = rank (M := M) (S ⊓ U.pow ι) := by
  rw [SubmoduleSystem.Sub.single_identity_eq_comap_submodule]
  exact comap_submodule_sel (Equiv.prodPUnit ι).symm _ (fun k => by simp)
    (fun k i h => ite_eq_right fun e => h (by simp [e])) _

end FiniteMassSubmoduleSystem

def FiniteMassSubmoduleSystem.Indep (M : FiniteMassSubmoduleSystem.{u} R) (𝒲 matrixSubCardIdentity : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ matrixSubCardIdentity κ,
    FiniteMassSubmoduleSystem.rank (M := M) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T

namespace FiniteMassSubmoduleSystem.Indep
variable {M : FiniteMassSubmoduleSystem.{u} R} {𝒲 matrixSubCardIdentity : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type} [Fintype ι]
  [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 matrixSubCardIdentity) : M.Indep matrixSubCardIdentity 𝒲 := fun T hT S hS => by
  rw [single_identity_single_identity_condition, h S hS T hT, mul_comm]
variable (h : M.Indep 𝒲 matrixSubCardIdentity) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSubCardIdentity)
include h c c'
theorem rank_inf_pow {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ matrixSubCardIdentity Unit) :
    FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ U.pow ι) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank U := by
  rw [← single_identity_submodule_system, h S hS U hU]
theorem submodule_system_identity_closed (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ matrixSubCardIdentity Unit) : SubmoduleSystem.Sub.isUnitGtElim v (fun i => V i ⊓ U) = SubmoduleSystem.Sub.isUnitGtElim v V ⊓ U.pow ι := by
  rw [SubmoduleSystem.Sub.sub_identity_lattice_systems_and_degrees, SubmoduleSystem.Sub.sub_identity_lattice_systems_and_degrees, SubmoduleSystem.Sub.product_submodules_identity_closed]
  generalize (fun j (p : Unit × κ) => v j p.2 : Matrix ι (Unit × κ) R) = t
  have hS := c.product_submodules hV
  refine eq_of_le_of_rank_ge (le_inf (SubmoduleSystem.Sub.mono_identity t inf_le_left)
    ((SubmoduleSystem.Sub.mono_identity t inf_le_right).trans (SubmoduleSystem.Sub.arithmetic_action_sum_mem_le t U))) ?_
  have h₁ := rank_eq_rank_map_add_rank_inf_ker (M := M) t (SubmoduleSystem.Sub.pi V ⊓ U.pow _)
  rw [inf_right_comm, h.rank_inf_pow c c' hS hU, h.rank_inf_pow c c' (c.inf _ hS _ (c.comap t _ (c.bot ι))) hU,
    rank_eq_rank_map_add_rank_inf_ker t (SubmoduleSystem.Sub.pi V)] at h₁
  rw [h.rank_inf_pow c c' (c.map t _ hS) hU]
  linarith
private theorem sub_bot : SublatticeBotTopIciData (L := M.Sub Unit) c.iffLinearIndependentSubmodule c'.iffLinearIndependentSubmodule :=
  ⟨c.bot _, c.top _, c'.bot _, c'.top _, fun U hU V hV => by
    simpa only [SubmoduleSystem.Sub.n_identity, sub_card_eq] using h.rank_inf_pow c c' hU hV⟩
variable {y y' z z' : M.F} (hm : M.mass = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ matrixSubCardIdentity Unit)
include hm hy hz
theorem prod_identity_gaussian_models (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ matrixSubCardIdentity Unit) :
    L2Filtration.jointRankMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((L2Filtration.jointRankMeasure y y').prod (L2Filtration.jointRankMeasure z z')).map fun p => p.1 + p.2 :=
  (h.sub_bot c c').prod_identity_gaussian_models hy hz hy' hz'
theorem dist_identity_sublattice_bot_top_ici_data (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ matrixSubCardIdentity Unit)
    (h0 : y.firstMoment = y'.firstMoment) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (h.sub_bot c c').dist_identity_sublattice_bot_top_ici_data hy hz hy' hz' hm h0
end FiniteMassSubmoduleSystem.Indep

theorem IndependentRanksMultiply.p_eq_zero {N : Type} [CoordinateAlphabet N] [DecidableEq N] {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K}
    {Q : PartitionPath N → Prop} {F : PartitionPath N → M.F} (h : IndependentRanksMultiply Q F) {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | SubmoduleSystem.GeneratedBy (stepSubspacesOn Q F I) ι S}) fun ι _ => {S | SubmoduleSystem.GeneratedBy (stepSubspacesOn Q F I') ι S} :=
  fun S hS T hT => h I I' hd S T hS hT

end ArithmeticProofFramework
