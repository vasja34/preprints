-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.LowSub
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.Closed

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem SubmoduleSystem.Sub.single_identity_iff {M : SubmoduleSystem.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr submodule_system_iff (submodule_system_iff_arithmetic_action.trans ?_)
  rw [arithmetic_action_identity_s_identity Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact submodule_system_iff

namespace SubmoduleSystem.ClosedImpl
variable {M : SubmoduleSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubmoduleSystem.ClosedImpl 𝒲)
include c
theorem cone_in_proof_systems_of_submodules (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
theorem comap_linear_map {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [pow_eq_enn_real]
  exact Finset.inf_induction (c.cone_in_proof_systems_of_submodules ι) c.inf fun _ _ => c.comap _ _ h
end SubmoduleSystem.ClosedImpl

namespace FiniteMassSubmoduleSystem
variable {M : FiniteMassSubmoduleSystem.{u} R} {𝒲 matrixSubCardIdentity : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 matrixSubCardIdentity) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSubCardIdentity)
include h c c'
theorem sup_le_inf_le_inf_right_eq {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ matrixSubCardIdentity Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (eq_of_le_of_rank_ge (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
  have h₁ := rank_sup_add_rank_inf (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [← inf_inf_distrib_right, h.rank_inf_pow c c' hS hU, h.rank_inf_pow c c' hS' hU,
    h.rank_inf_pow c c' (c.inf _ hS _ hS') hU] at h₁
  rw [h.rank_inf_pow c c' (c.sup _ hS _ hS') hU, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (rank_sup_add_rank_inf S S')]
  exact le_of_eq (by ring)
theorem le_inf_mono_identity_eq (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ matrixSubCardIdentity Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (eq_of_le_of_rank_ge (le_inf (mono_identity t inf_le_left) ((mono_identity t inf_le_right).trans (arithmetic_action_sum_mem_le t U)))
    ?_).symm
  have h₁ := rank_eq_rank_map_add_rank_inf_ker t (S ⊓ U.pow ι)
  rw [inf_right_comm, h.rank_inf_pow c c' hS hU,
    h.rank_inf_pow c c' (c.inf _ hS _ (c.comap t _ (c.bot κ))) hU, rank_eq_rank_map_add_rank_inf_ker t S] at h₁
  rw [h.rank_inf_pow c c' (c.map t _ hS) hU]
  linarith
end Indep

theorem comap_submodule_eq_sub_hs_inf (t : Matrix κ ι R) (B : M.Sub κ) : rank (M := M) (B.comap t) =
    rank (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (rank (⊤ : M.Sub ι) - rank (M := M) ((⊤ : M.Sub ι).map t)) := by
  rw [rank_eq_rank_map_add_rank_inf_ker t (B.comap t), comap_submodule_eq_sub, inf_eq_right.2 (monotone_setoid t bot_le), rank_eq_rank_map_add_rank_inf_ker t ⊤, top_inf_eq]
  ring

namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)

def subHSInf (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.grImpl.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.framePre S}
def subGaussianModels (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.grImpl.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.subFiniteMassSystems ι S}

variable {C}
theorem step_membership_hs_inf (c : SubmoduleSystem.ClosedImpl 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.oneLeValuation j S ∈ 𝒲 ι := c.sup _ (c.inf _ hS _ (c.comap_linear_map (hC _))) _ (c.comap_linear_map (hC _))

theorem submodule_system_closed_hs_inf (c : SubmoduleSystem.ClosedImpl 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : SubmoduleSystem.ClosedImpl (C.subHSInf 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.frame_pre_eq_bot fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (step_membership_hs_inf c hC j (hS j)) _ (step_membership_hs_inf c hC j (hS' j)), C.frame_pre_identity S S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (step_membership_hs_inf c hC j (hS j)) _ (step_membership_hs_inf c hC j (hS' j)), C.frame_pre_identity_gaussian_models S S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.comap_linear_map (hC _))), C.frame_pre_identity_matrix t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (step_membership_hs_inf c hC j (hS j)), C.frame_pre_identity_comap t S⟩

theorem single_identity_identity_hs_inf (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.oneLeValuation j S).rectProd (C.oneLeValuation j T) = (C.oneLeValuation j S).rectProd T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h₁, h₂⟩ := single_identity_iff.1 hx
    choose y hy z hz e using fun i => add_iff_s_identity.1 (h₂ i)
    refine add_iff_s_identity.2 ⟨fun p => y p.1 p.2, single_identity_iff.2 ⟨fun k => ?_, fun i => (hy i).1⟩, fun p => z p.1 p.2,
      aeval_mem_submodule_fix_sub.2 fun p => aeval_mem_submodule_fix_sub.1 (hz p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have : (fun i => y i k) = (fun i => x (i, k)) - fun i => z i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    rw [this]
    exact Submodule.sub_mem _ (h₁ k) (C.low_bound_low_sub j S (aeval_mem_submodule_fix_sub.2 fun i => aeval_mem_submodule_fix_sub.1 (hz i) k))
  · obtain ⟨h₁, h₂⟩ := single_identity_iff.1 hx
    exact single_identity_iff.2 ⟨h₁, fun i => (le_sup_left : _ ≤ C.oneLeValuation j T)
      ⟨h₂ i, aeval_mem_submodule_fix_sub.2 fun k => aeval_mem_submodule_fix_sub.1 (C.sup_le_inf_le_right_le j S (h₁ k)) i⟩⟩
  · exact single_identity_iff.2 ⟨fun k => C.low_bound_low_sub j S (aeval_mem_submodule_fix_sub.2 fun i => aeval_mem_submodule_fix_sub.1 hx (i, k)),
      fun i => C.low_bound_low_sub j T (aeval_mem_submodule_fix_sub.2 fun k => aeval_mem_submodule_fix_sub.1 hx (i, k))⟩

theorem single_identity_eq_low (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.oneLeValuation j S).rectProd T ⊓ C.low (ι × κ) j = (C.low ι j).rectProd T := a_eq_b fun x => by
  simp only [iff_iff, single_identity_iff]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => aeval_mem_submodule_fix_sub.2 fun i => aeval_mem_submodule_fix_sub.1 h₂ (i, k), h₁.2⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨fun k => C.low_bound_low_sub j S (h₁ k), h₂⟩, aeval_mem_submodule_fix_sub.2 fun p => aeval_mem_submodule_fix_sub.1 (h₁ p.2) p.1⟩⟩

theorem frame_pre_identity_hs_inf (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.framePre S).rectProd (C.subFiniteMassSystems κ T) = C.framePre fun j => (C.oneLeValuation j (S j)).rectProd T := C.g_identity_low_sub fun x => by
  have e : ∀ j, C.oneLeValuation j ((C.oneLeValuation j (S j)).rectProd T) = (C.oneLeValuation j (S j)).rectProd (C.oneLeValuation j T) := fun j => by
    rw [single_identity_identity_hs_inf, oneLeValuation, inf_eq_left.2]
    exact fun y hy => aeval_mem_submodule_fix_sub.2 fun p => aeval_mem_submodule_fix_sub.1 (C.sup_le_inf_le_right_le j _ ((single_identity_iff.1 hy).1 p.2)) p.1
  rw [frame_pre_identity_low_sub, single_identity_iff, frame_pre_iff_mul]
  simp only [e, single_identity_iff, forall_and]
  refine and_congr ?_ ?_ <;> rw [forall_comm]
  · exact forall_congr' fun k => C.frame_pre_iff_mul (x := fun i => x (i, k))
  · exact forall_congr' fun i => C.frame_pre_iff_mul (x := fun k => x (i, k))

variable (h : M.Indep 𝒲 matrixSubCardIdentity) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSubCardIdentity) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem indep_in_proof_hs_inf : C.grImpl.Indep (C.subHSInf 𝒲) (C.subGaussianModels matrixSubCardIdentity) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [frame_pre_identity_hs_inf, frame_pre_low, frame_pre_low, bot_le_low_sub, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cell_eq_f_iff, single_identity_eq_low, inf_eq_left.2, h _ (step_membership_hs_inf c hC j (hS j)) _ hT, h _ (c.comap_linear_map (hC _)) _ hT,
    sub_mul]
  exact fun y hy => aeval_mem_submodule_fix_sub.2 fun p => aeval_mem_submodule_fix_sub.1 (C.sup_le_inf_le_right_le j _ ((single_identity_iff.1 hy).1 p.2)) p.1

include c'
theorem indep_hs_eq {S S' : M.Sub ι} (hS : S ∈ matrixSubCardIdentity ι) (hS' : S' ∈ matrixSubCardIdentity ι) :
    C.subFiniteMassSystems ι (S ⊔ S') = C.subFiniteMassSystems ι S ⊔ C.subFiniteMassSystems ι S' := by
  rw [frame_pre_identity_low_sub, frame_pre_identity_low_sub, frame_pre_identity_low_sub, frame_pre_identity_gaussian_models, ← frame_pre_identity_step]
  congr 1
  funext j
  rw [oneLeValuation, oneLeValuation, oneLeValuation, Indep.sup_le_inf_le_inf_right_eq h.symm c' c hS hS' (hC _), sup_sup_distrib_right]
theorem monotone_map_inf_le_eq_hs_inf {S S' : M.Sub ι} (hS : S ∈ matrixSubCardIdentity ι) (hS' : S' ∈ matrixSubCardIdentity ι) :
    C.subFiniteMassSystems ι (S ⊓ S') = C.subFiniteMassSystems ι S ⊓ C.subFiniteMassSystems ι S' := by
  refine eq_of_le_of_rank_ge ((C.subFiniteMassSystems ι).monotone.map_inf_le S S') ?_
  have h₁ := rank_sup_add_rank_inf (C.subFiniteMassSystems ι S) (C.subFiniteMassSystems ι S')
  rw [← indep_hs_eq h c c' hC hS hS', bot_le_low_sub, bot_le_low_sub, bot_le_low_sub, ← rank_sup_add_rank_inf S S'] at h₁
  rw [bot_le_low_sub]
  linarith
theorem indep_inf_assoc_eq (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ matrixSubCardIdentity ι) :
    C.subFiniteMassSystems κ (S.map t) = (C.subFiniteMassSystems ι S).map t := by
  rw [frame_pre_identity_low_sub, frame_pre_identity_low_sub, frame_pre_identity_matrix]
  refine C.frame_pre_identity_one_le_valuation fun j => ?_
  rw [← Indep.le_inf_mono_identity_eq h.symm c' c t hS (hC _), oneLeValuation, oneLeValuation, inf_assoc, inf_idem]
theorem comap_submodule_identity_hs_inf (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ matrixSubCardIdentity κ) :
    C.subFiniteMassSystems ι (S.comap t) = (C.subFiniteMassSystems κ S).comap t := by
  refine eq_of_le_of_rank_ge (C.mapLeCellBound.le_comap t S) ?_
  rw [comap_submodule_eq_sub_hs_inf, bot_le_low_sub, comap_submodule_eq_sub_hs_inf, ← top_identity_low_sub, ← indep_inf_assoc_eq h c c' hC t (c'.cone_in_proof_systems_of_submodules ι),
    ← monotone_map_inf_le_eq_hs_inf h c c' hC (c'.map t _ (c'.cone_in_proof_systems_of_submodules ι)) hS, bot_le_low_sub, bot_le_low_sub, bot_le_low_sub]

theorem submodule_system_closed : SubmoduleSystem.ClosedImpl (C.subGaussianModels matrixSubCardIdentity) where
  bot ι _ := ⟨⊥, c'.bot ι, C.bot_identity_low_sub.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (monotone_map_inf_le_eq_hs_inf h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (indep_hs_eq h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (indep_inf_assoc_eq h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (comap_submodule_identity_hs_inf h c c' hC t hS).symm⟩

theorem low_inf_le_inf_left_le (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ matrixSubCardIdentity Unit) :
    C.oneLeValuation j U ⊓ C.oneLeValuation j V ≤ C.oneLeValuation j (U ⊓ V) := by
  have h₁ : C.oneLeValuation j U ⊓ C.oneLeValuation j V ≤ C.oneLeValuation j U ⊓ V ⊔ C.low Unit j := by
    refine (inf_le_inf_left _ (sup_le_sup_right inf_le_left _ : C.oneLeValuation j V ≤ V ⊔ C.low Unit j)).trans ?_
    rw [inf_sup_assoc_of_le _ (C.low_bound_low_sub j U)]
  have h₂ := h.sup_le_inf_le_inf_right_eq c c' (c.inf _ hU _ (c.comap_linear_map (ι := Unit) (hC j.castSucc)))
    (c.comap_linear_map (ι := Unit) (hC j.succ)) hV
  rw [n_identity V] at h₂
  refine h₁.trans (sup_le ?_ le_sup_right)
  rw [oneLeValuation, h₂]
  exact sup_le_sup (inf_right_comm _ _ _).le inf_le_left

end SubAntiAntitoneCastSuccLeSuccData
end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
