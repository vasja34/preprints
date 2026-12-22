-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.Chart
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def matrixConstSubSub (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => matrixFrobenius (g i.1) (q i.1) e i.2 j

abbrev subConstSubSub (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := subAppSub (fun v => Sigma.mk v) Λ

theorem sum_identity_const_sub_sub (Λ : ∀ v, M.Sub (Fin (q v))) : rank (subConstSubSub q Λ) = ∑ v, rank (Λ v) :=
  sum_identity_app_sub Function.bijective_id Λ

theorem comap_submodule_identity_const_sub_sub (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (subConstSubSub q Λ).comap (matrixConstSubSub g q e) = ⨅ v, (Λ v).comap (matrixFrobenius (g v) (q v) e) :=
  a_eq_b fun _ => (submodule_system_iff_arithmetic_action.trans (iff_app _)).trans (Iff.symm iff_key_inf)

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem matrix_bound_const_sub_sub (e : ℕ) : (𝔟.b e).map (matrixConstSubSub g q e) ≤ subConstSubSub q fun v => 𝔟.supportMemIdeal (g v) (q v) :=
  iff_app_le _ fun v => (comap_submodule_identity_chart (hg v) (q v) _).trans_le
    (le_iSup (fun e => ((𝔟.b e).comap (symPowMatrix (g v) e)).map (trunc K (q v) e)) e)

theorem sat_mk_eq_zero : FamDegNatDegreeTruncData 𝔟.b (∏ v, rowPolynomial (g v) 0 ^ q v) (∑ v, q v) :=
  FamDegNatDegreeTruncData.inl_mem_inr _ fun v => (FamDegNatDegreeTruncData.nat_degree_ne_eval 𝔟.sat fun h => hg v <| by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁]).pow (q v)

theorem prod_ne_zero : ∏ v, rowPolynomial (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => hg v <| by
    have h₀ := congrArg (fun p : K[X] => p.coeff 1) h
    have h₁ := congrArg (fun p : K[X] => p.coeff 0) h
    simp only [rowPolynomial, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h₀ h₁
    simp_all [Matrix.det_fin_two]

variable (matrixTaggedFunctionalRealization : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include matrixTaggedFunctionalRealization

theorem comap_submodule_matrix_const_sub_sub (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    rank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.comap (matrixConstSubSub g q _)) - rank (𝔟.b e) =
      rank (M := M) ((𝔟.b (e + ∑ v, q v)).map (matrixConstSubSub g q _) ⊓ T) := by
  have hsatImpl := sat_mk_eq_zero 𝔟 q hg
  have hkerImpl : SubmoduleSystem.Sub.comap (matrixConstSubSub g q (e + ∑ v, q v)) (⊥ : M.Sub _) = _ := (matrix_in_proof_support_monomial_eq g hg matrixTaggedFunctionalRealization q e).2
  have htop : (T.comap (matrixConstSubSub g q (e + ∑ v, q v))).comap (polyMulMatrix (∏ v, rowPolynomial (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (comap_submodule_iff.1 (hkerImpl.ge.trans (monotone_setoid _ bot_le)))
  rw [comap_submodule_inf_comm_eq (submodule_system_sub_hsat_impl (prod_ne_zero q hg) e _ hsatImpl.deg) hkerImpl, map_inf_comap, comap_submodule_identity_order_on_submodules, htop,
    inf_top_eq, hsatImpl.comap_eq e _ rfl, add_sub_cancel_right]

theorem tendsto_gt_pull_eq_fam (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => rank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap (matrixFrobenius (g v) (q v) _)) -
      rank (𝔟.b e)) atTop (𝓝 (∑ v, rank (M := M) (𝔟.supportMemIdeal (g v) (q v) ⊓ Λ v))) := by
  set T := subConstSubSub q fun v => 𝔟.supportMemIdeal (g v) (q v) with hT
  set I : ℕ → M.Sub (Σ v, Fin (q v)) := fun e => (𝔟.b (e + ∑ v, q v)).map (matrixConstSubSub g q _) with hI
  have hle : ∀ e, I e ≤ T := fun e => matrix_bound_const_sub_sub 𝔟 q hg _
  have hlim : Tendsto (fun e => rank (I e)) atTop (𝓝 (rank T)) := by
    have h := tendsto_gt_at_top_chart 𝔟 (∑ v, q v)
    simp only [hT, sum_identity_const_sub_sub, mul_identity_pull_eq_fam _ (hg _), ← Finset.sum_mul, ← Nat.cast_sum]
    refine h.congr fun e => ?_
    simpa using comap_submodule_matrix_const_sub_sub 𝔟 q hg matrixTaggedFunctionalRealization e ⊤
  simp only [← comap_submodule_identity_const_sub_sub, comap_submodule_matrix_const_sub_sub 𝔟 q hg matrixTaggedFunctionalRealization]
  rw [← sum_identity_const_sub_sub, show (subConstSubSub q fun v => 𝔟.supportMemIdeal (g v) (q v) ⊓ Λ v) = T ⊓ subConstSubSub q Λ from
    (iff_iff_forall_and_gt _ _ _).symm]
  have hlowImpl : Tendsto (fun e => rank (M := M) (T ⊓ subConstSubSub q Λ) - (rank T - rank (I e))) atTop
      (𝓝 (rank (M := M) (T ⊓ subConstSubSub q Λ))) := by
    simpa using (hlim.const_sub (rank T)).const_sub (rank (M := M) (T ⊓ subConstSubSub q Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlowImpl tendsto_const_nhds (fun e => ?_) fun e =>
    pow_le_pow_left_succ_le_succ_le (inf_le_inf_right _ (hle e))
  have h := RealValuedLattice.sub_le_add (L := M.Sub _) (subConstSubSub q Λ) (hle e)
  rw [inf_comm _ T, inf_comm _ (I e)] at h
  exact sub_le_comm.1 h

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
