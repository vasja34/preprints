-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open SubmoduleSystem SubmoduleSystem.Sub

theorem arithmetic_action_eq_cast_le (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [arithmetic_action_eq_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · rw [trunc, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right fun e' : (i : ℕ) = j => h (e' ▸ j.2), zero_smul]

theorem arithmetic_action_cons (q : ℕ) (x : Fin q → M.W) :
    arithmeticAction M.W (polyMulMatrix (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  rw [arithmetic_action_eq_sum]
  simp only [polyMulMatrix, ← pow_add, coeff_X_pow]
  refine Fin.cases ?_ (fun r => ?_) r
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [add_comm]
    · rw [ite_eq_right fun e => hj (Fin.ext (by simp at e; omega)), zero_smul]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

def truncInProof (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  FiniteMassSubmoduleSystem.rank (M := M) (𝔟.supportMemIdeal g q ⊓ piSubspace fun i : Fin q => X i)

theorem value_eq_zero_trunc (X : ℕ → M.Sub Unit) : 𝔟.truncInProof g 0 X = 0 := by
  rw [truncInProof, s_identity_lattice_systems_and_degrees (_ ⊓ _) ⊥, FiniteMassSubmoduleSystem.rank_bot]

theorem add_identity_unit (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.truncInProof g (q + 1) X = 𝔟.truncInProof g q X + 𝔟.rank := by
  have pre : (piSubspace fun i : Fin (q + 1) => X i) = (piSubspace fun i : Fin q => X i).comap (trunc K q (q + 1)) := by
    refine a_eq_b fun x => ?_
    simp only [Sub.submodule_system_iff_arithmetic_action, iff_equiv_identity, arithmetic_action_eq_cast_le, Fin.forall_fin_succ', Fin.val_last, h, Sub.x_mem_sub, and_true]
    refine forall_congr' fun i => ?_
    rw [dite_eq_left (i.2.trans q.lt_succ_self)]
    rfl
  have fueterPolyaConjectureStatement := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K q (q + 1)) (𝔟.supportMemIdeal g (q + 1))
  rw [𝔟.trunc_identity hg q.le_succ, 𝔟.mul_identity_pull_eq_fam hg, 𝔟.mul_identity_pull_eq_fam hg] at fueterPolyaConjectureStatement
  rw [truncInProof, truncInProof, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K q (q + 1)), pre, map_inf_comap, 𝔟.trunc_identity hg q.le_succ, inf_assoc,
    inf_eq_right.2 (Sub.monotone_setoid _ bot_le)]
  push_cast at fueterPolyaConjectureStatement
  linarith

theorem add_identity_trunc (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.truncInProof g (q + 1) X = 𝔟.truncInProof g q fun i => X (i + 1) := by
  rw [truncInProof, truncInProof, ← FiniteMassSubmoduleSystem.sub_inf_bot_eq (submodule_system_sub_hsat_impl (pow_ne_zero 1 X_ne_zero) q 1 (by simp)),
    ← 𝔟.comap_submodule_identity_pull_eq_fam hg q 1, inf_comm (Sub.comap _ _), map_inf_comap, inf_comm]
  congr 2
  refine a_eq_b fun x => ?_
  simp only [Sub.spec_iff_top, iff_equiv_identity, arithmetic_action_cons, Fin.forall_fin_succ, Fin.val_zero, h, Sub.sub_iff_s_identity, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

theorem add_identity_saturated_families (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.truncInProof g (q + n) X = 𝔟.truncInProof g q X + n * 𝔟.rank := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, 𝔟.add_identity_unit hg (h _ (by omega)), ih]; push_cast; ring

theorem add_identity_trunc_saturated_families (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.truncInProof g (q + n) X = 𝔟.truncInProof g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.add_identity_trunc hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl

theorem arithmetic_action_coord_eq (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.truncInProof g 1 X = FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (onePointMatrix g) ⊓ X 0) := by
  have co : ∀ x : Fin 1 → M.W, arithmeticAction M.W (coordImpl K 1 0) x = fun _ => x 0 := fun x => by
    funext u
    simp [arithmetic_action_eq_sum, coordImpl]
  have ker : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (coordImpl K 1 0) ⊥ = ⊥ := bot_unique fun x hx => by
    rw [Sub.submodule_system_iff_arithmetic_action, co] at hx
    exact Sub.sub_iff_s_identity.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact congrFun (Sub.sub_iff_s_identity.1 hx) ())
  rw [truncInProof, ← FiniteMassSubmoduleSystem.sub_inf_bot_eq ker, ← 𝔟.coord_identity hg, ← map_inf_comap]
  congr 3
  exact a_eq_b fun x => by simp [iff_equiv_identity, co]

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
