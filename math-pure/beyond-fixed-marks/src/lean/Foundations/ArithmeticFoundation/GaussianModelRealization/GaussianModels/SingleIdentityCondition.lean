-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.BinaryGaussianModel
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.KernelsElementsTheory
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : SubmoduleSystem.{u} R}

theorem iff_and_congr_swap {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr submodule_system_iff (submodule_system_iff_arithmetic_action.trans ?_)
  rw [arithmetic_action_identity_s_identity Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact submodule_system_iff

theorem comap_submodule_identity_gaussian_models (S : M.Sub ι) (T : M.Sub κ) : T.rectProd S = (S.rectProd T).comap (selImpl R (Equiv.prodComm ι κ)) :=
  a_eq_b fun _ => iff_and_congr_swap.trans <| and_comm.trans <| Iff.symm <| comap_submodule_iff_order_on_submodules.trans iff_and_congr_swap

theorem sub_eq_bot_single_identity_condition (T : M.Sub κ) : (⊥ : M.Sub ι).rectProd T = ⊥ :=
  bot_unique fun _ hx => sub_iff_s_identity.2 <| funext fun p => congrFun (sub_iff_s_identity.1 ((iff_and_congr_swap.1 hx).1 p.2)) p.1

open Classical in
def matrixSingleIdentityCondition (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem arithmetic_action_identity_single_identity_condition (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    arithmeticAction M.W (matrixSingleIdentityCondition κ t) x p = arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  rw [arithmetic_action_eq_sum, arithmetic_action_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun k _ hk => by simp [matrixSingleIdentityCondition, hk.symm]) (by simp)]
  simp [matrixSingleIdentityCondition]

theorem matrix_identity_single_identity_condition (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (matrixSingleIdentityCondition κ t)).map (matrixSingleIdentityCondition κ s) = X.map (matrixSingleIdentityCondition κ (s * t)) := by
  have mul : ∀ x : ι × κ → M.W,
      arithmeticAction M.W (matrixSingleIdentityCondition κ s) (arithmeticAction M.W (matrixSingleIdentityCondition κ t) x) = arithmeticAction M.W (matrixSingleIdentityCondition κ (s * t)) x := fun x => by
    funext p
    simp only [arithmetic_action_identity_single_identity_condition, arithmetic_action_identity]
  refine a_eq_b fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mul x⟩

theorem matrix_bound_single_identity_condition (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.rectProd T).map (matrixSingleIdentityCondition κ t) ≤ (S.map t).rectProd T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := iff_and_congr_swap.1 hx
  simp only [iff_and_congr_swap, arithmetic_action_identity_single_identity_condition]
  refine ⟨fun k => ⟨_, col k, rfl⟩, fun j => ?_⟩
  rw [show (fun k => arithmeticAction M.W t (fun i => x (i, k)) j) = ∑ i, t j i • fun k => x (i, k) from
    funext fun k => by simp [arithmetic_action_eq_sum]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)

theorem comap_submodule_identity_single_identity_condition (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.rectProd T ⊓ comap (matrixSingleIdentityCondition κ t) ⊥ = (S ⊓ comap t ⊥).rectProd T :=
  a_eq_b fun x => by
    simp only [iff_iff, iff_and_congr_swap, submodule_system_iff_arithmetic_action, sub_iff_s_identity, funext_iff, arithmetic_action_identity_single_identity_condition, forall_and, Prod.forall,
      Pi.zero_apply]
    rw [forall_comm (α := ι')]
    tauto

theorem matrix_eq_comap_submodule_single_identity_condition [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ comap (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ comap k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← map_inf_comap, comap_eq_v, h_identity]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.fromRows_mul]
  have statement_eq_proof_type : ∀ x ∈ (n ⊓ comap k ⊥).1,
      arithmeticAction M.W (Matrix.fromRows k p) x = arithmeticAction M.W (Matrix.fromRows (0 : Matrix μ ι R) p) x := fun x hx => by
    rw [arithmetic_action_eq_elim, arithmetic_action_eq_elim, arithmetic_action_eq_zero, sub_iff_s_identity.1 (submodule_system_iff_arithmetic_action.1 hx.2)]
  exact a_eq_b fun y => exists_congr fun x => and_congr_right fun hx => by rw [statement_eq_proof_type x hx]

theorem comap_submodule_identity_matrix (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ comap k ⊥ ⊓ comap p ⊥ = n ⊓ comap (Matrix.fromRows k p) ⊥ :=
  a_eq_b fun x => by
    simp only [iff_iff, submodule_system_iff_arithmetic_action, sub_iff_s_identity, arithmetic_action_eq_elim, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, and_assoc]

theorem comap_submodule_single_identity_condition [DecidableEq ι'] :
    comap (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  bot_unique fun x hx => sub_iff_s_identity.2 <| funext fun i => by
    simpa [arithmetic_action_eq_elim] using congrFun (sub_iff_s_identity.1 (submodule_system_iff_arithmetic_action.1 hx)) (.inr i)

end Elements

section absSubNonpos
variable {M : FiniteMassSubmoduleSystem.{u} R}

theorem single_identity_single_identity_condition (S : M.Sub ι) (T : M.Sub κ) : rank (M := M) (T.rectProd S) = rank (M := M) (S.rectProd T) := by
  rw [comap_submodule_identity_gaussian_models, comap_submodule_sel]

def SingleIdentityCondition (T : M.Sub κ) (S : M.Sub ι) : Prop := rank (M := M) (S.rectProd T) = rank S * rank T

theorem matrix_comap_submodule_single_identity_condition (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    rank (M := M) (S.rectProd T) =
      rank (M := M) ((S.rectProd T).map (matrixSingleIdentityCondition κ t)) + rank (M := M) ((S ⊓ comap t ⊥).rectProd T) := by
  rw [← comap_submodule_identity_single_identity_condition, ← rank_eq_rank_map_add_rank_inf_ker]

theorem comap_submodule_add_le_add_left (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    rank (M := M) (S.rectProd T) ≤ rank (M := M) ((S.map t).rectProd T) + rank (M := M) ((S ⊓ comap t ⊥).rectProd T) := by
  rw [matrix_comap_submodule_single_identity_condition t]
  exact add_le_add_left (strict_mono_rank.monotone (matrix_bound_single_identity_condition t S T)) _

variable {T : M.Sub κ}

theorem matrix_in_proof_single_identity_condition (t : Matrix ι' ι R) {S : M.Sub ι} (hS : SingleIdentityCondition T S) (hK : SingleIdentityCondition T (S ⊓ comap t ⊥)) :
    rank (M := M) ((S.rectProd T).map (matrixSingleIdentityCondition κ t)) = rank (M := M) (S.map t) * rank T := by
  have e := matrix_comap_submodule_single_identity_condition t S T
  rw [hS, hK, rank_eq_rank_map_add_rank_inf_ker t S] at e
  linarith

theorem matrix_monotone (t : Matrix ι' ι R) {S : M.Sub ι} (hS : SingleIdentityCondition T S) (hK : SingleIdentityCondition T (S ⊓ comap t ⊥)) :
    rank (M := M) (S.map t) * rank T ≤ rank (M := M) ((S.map t).rectProd T) :=
  (matrix_in_proof_single_identity_condition t hS hK).ge.trans (strict_mono_rank.monotone (matrix_bound_single_identity_condition t S T))

theorem comap_submodule_image (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : SingleIdentityCondition T n)
    (hK : SingleIdentityCondition T (n ⊓ comap (π * q) ⊥)) (hq : SingleIdentityCondition T (n.map q)) :
    rank (M := M) ((n.map q ⊓ comap π ⊥).rectProd T) ≤ rank (M := M) (n.map q ⊓ comap π ⊥) * rank T := by
  have image : rank (M := M) (n.map (π * q)) * rank T ≤ rank (M := M) (((n.map q).rectProd T).map (matrixSingleIdentityCondition κ π)) := by
    rw [← matrix_in_proof_single_identity_condition _ hn hK, ← matrix_identity_single_identity_condition]
    exact strict_mono_rank.monotone (SubmoduleSystem.Sub.mono_identity _ (matrix_bound_single_identity_condition q n T))
  have e := matrix_comap_submodule_single_identity_condition π (n.map q) T
  rw [hq, rank_eq_rank_map_add_rank_inf_ker π (n.map q), SubmoduleSystem.Sub.h_identity] at e
  linarith

theorem comap_submodule_gaussian_models {n : M.Sub ι}
    (submoduleSingleIdentityCondition : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), SingleIdentityCondition T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), SingleIdentityCondition T (n ⊓ comap t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : SingleIdentityCondition T ((n ⊓ comap k ⊥).map p) := by
  classical
  refine le_antisymm ?_ (matrix_monotone p (kernels k) (by rw [comap_submodule_identity_matrix]; exact kernels _))
  have hn : SingleIdentityCondition T n := by simpa using submoduleSingleIdentityCondition (1 : Matrix ι ι R)
  have upper := comap_submodule_image (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) (Matrix.fromRows k p) hn
    (kernels _) (submoduleSingleIdentityCondition _)
  rw [matrix_eq_comap_submodule_single_identity_condition, sub_inf_bot_eq comap_submodule_single_identity_condition] at upper
  have lower := comap_submodule_add_le_add_left (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ((n ⊓ comap k ⊥).map p) T
  rw [comap_submodule_single_identity_condition, inf_bot_eq, sub_eq_bot_single_identity_condition, FiniteMassSubmoduleSystem.rank_bot, add_zero] at lower
  exact lower.trans upper

end absSubNonpos

end ArithmeticProofFramework.FlatRealization.KernelsElementsTheory
