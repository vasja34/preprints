-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.NodeGtAdd

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory
variable {B Z W V Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]

def HequivCondition (θ : B → Z → ℚ) : Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1

theorem prod_identity_convex_hull_perimeters (T : FamImpl B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ) (m : ℕ) :
    tensorPower m (T.fderivEqMul u θ) = (T.finrankEqSubmodule m).fderivEqMul (fun b z i => u b (z i)) fun b z => ∏ i, θ b (z i) := by
  funext x
  simp only [tensorPower, FamImpl.fderivEqMul, FamImpl.finrankEqSubmodule, Fintype.prod_sum, prod_mul_distrib]
  rw [← (Equiv.piComm fun (_ : B) (_ : Fin m) => Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  rfl

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem mul_identity_hequiv_condition (T : FamImpl B Z W V X) (m ν : ℕ) (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.finrankEqSubmodule (m * ν)).fderivEqMul (fun b z => (split m ν W).symm (u b (split m ν Z z))) (fun b z => θ b (split m ν Z z)) x =
      ((T.finrankEqSubmodule ν).finrankEqSubmodule m).fderivEqMul u θ fun v => split m ν (X v) (x v) := by
  simp only [FamImpl.fderivEqMul, FamImpl.finrankEqSubmodule]
  rw [← (Equiv.piCongrRight fun _ : B => split m ν Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [split, Function.uncurry]

private theorem key_identity {J : Type} [Fintype J] [DecidableEq J] (T : FamImpl B Z W V X) (u : B → Z → W)
    (key : Z → J) (c : B → J → ℚ) : T.fderivEqMul u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.fderivEqMul u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, FamImpl.fderivEqMul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => key (z b))]
  · simp
  · intro γ _ hγ
    rw [Fintype.prod_boole, ite_eq_right fun h => hγ (funext h).symm, zero_mul, mul_zero]
  · simp

private def ltSuccOfLeCardLeUniv [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem prod_identity_hequiv_condition [DecidableEq Z] {m : ℕ} (f : Z → ℚ) (z : Fin m → Z) :
    ∏ i, f (z i) = ∏ a, f a ^ (ltSuccOfLeCardLeUniv z a : ℕ) := by
  rw [← prod_fiberwise univ z]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, prod_const]
  rfl

private theorem a_le_b_hequiv_condition {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have differentiableOnEqExp : Tendsto (fun m : ℕ => Real.log (m + 1) / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun m : ℕ => b + c * (Real.log (m + 1) / m)) atTop (𝓝 b) := by
    simpa using (differentiableOnEqExp.const_mul c).const_add b
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hm']
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : TensorValuation Q) {T : FamImpl B Z W V X} (y : V → Q)

private theorem polynomial_le_s {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, HequivCondition θ → (T.finrankEqSubmodule m).fderivEqMul u θ ≠ 0 →
    F.val (labelledTensor ((T.finrankEqSubmodule m).fderivEqMul u θ) y) ≤ m * s) (u : B → Z → W) (θ : B → Z → ℚ) (h0 : T.fderivEqMul u θ ≠ 0) :
    F.val (labelledTensor (T.fderivEqMul u θ) y) ≤ s := by
  classical
  refine a_le_b_hequiv_condition (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have hsum := prod_identity_convex_hull_perimeters T u θ m
  simp only [prod_identity_hequiv_condition] at hsum
  rw [key_identity (T.finrankEqSubmodule m) _ ltSuccOfLeCardLeUniv fun b τ => ∏ a, θ b a ^ (τ a : ℕ)] at hsum
  have hle := F.infinite_place_le_log_height _ y (s := m * s) (fun γ hγ => by
    rw [F.smul (left_ne_zero_of_smul hγ)]
    exact h m hm _ _ (fun b z => by split_ifs <;> simp) (right_ne_zero_of_smul hγ))
    (hsum ▸ ArithmeticProofFramework.value_ne_zero_node_gt_add h0 m)
  rw [← hsum, F.pow] at hle
  simpa [mul_assoc] using hle

theorem polynomial_le_mul {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, HequivCondition θ → (T.finrankEqSubmodule ν).fderivEqMul u θ ≠ 0 →
    F.val (labelledTensor ((T.finrankEqSubmodule ν).fderivEqMul u θ) y) ≤ ν * s) (ν : ℕ) (u : B → (Fin ν → Z) → Fin ν → W)
    (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.finrankEqSubmodule ν).fderivEqMul u θ ≠ 0) : F.val (labelledTensor ((T.finrankEqSubmodule ν).fderivEqMul u θ) y) ≤ ν * s := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simpa using log_bound_node_gt_add F ((T.finrankEqSubmodule 0).fderivEqMul u θ) y
  refine polynomial_le_s F y (fun m hm u' θ' hθ h0Impl => ?_) u θ h0
  have hequiv := ProtectedCondition.of_isomorphic (fun v => split m ν (X v)) (mul_identity_hequiv_condition T m ν u' θ')
  rw [← F.congr hequiv, ← mul_assoc, ← Nat.cast_mul]
  exact h _ (Nat.mul_pos hm hν) _ _ (fun b z => hθ b _) (hequiv.2.finrank_bound.lam_ne_zero h0Impl)

end ArithmeticProofFramework.FlatRealization.PosIsBoundedTheory
