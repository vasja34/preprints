-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.LoadDistCondition
public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.MemConst
import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.LogBound

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.OffDiagOneLtTwoTheory
open GridTensorNetworks

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → EuclideanPlane} {hm : MvPolynomialMatrix κ → Λ}
  {L : Fin 3 → (WeierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ} {H : ℝ}

def LogIdentityLogCondition (u J : ℕ) (L : Fin 3 → (WeierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (WeierstrassCurveSubmodule → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      expIntegral L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ MaxConditionCondition (H ^ k) (R P) (logIdentity loadInProof fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem push_identity_log_identity_log_condition [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (hcoImpl : LoadDistCondition pos hm h)
    (hu : 300 ≤ u) (hJ0Impl : 0 < J) (hJImpl : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : LogIdentityLogCondition u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → GeneratorsCondition (κ * h) k}
    (hτ : τ ∈ comapBoundZeroLeOneLe (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (LamDenseIsDenseLamData (κ * h) → Fin (u * k + 1)) → (MvPolynomialMatrix (κ * h) → Fin k → Fin (2 ^ u)) → ℚ, elimEqMatrix L (τ 0) = ∑ P, R P ∧
      ∀ P, MaxConditionCondition ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ existsTop) (R P)) (tensorPower n (tensorPower β (expLenUniv pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hsum hP using fun s : LamDenseIsDenseLamData (κ * h) => hH k (fun c => τ 0 s c) (Nat.lt_succ_iff.1 (τ 0 s 0).2)
  refine ⟨fun P => algebraMapIdentitySumProductFormulas fun s => R s (P s), ?_, fun P => ⟨?_, fun x => ?_⟩⟩
  · simp only [elimEqMatrix, hsum, alg_polynomial_gt]
  · refine MaxConditionCondition.le_rfl_protected_sub (push_exists_top_load_dist_condition hpos hcoImpl _ (fun s => sz s (P s)) (fun s => (hP s _).1)
      (fun s => (hP s _).2.1) (show 0 < u by omega) ?_) (of_isomorphic_equiv _ n β).1
    have hOffDiag := card_inl_le_card hu hJ0Impl hJImpl hτ _ fun s => (hP s (P s)).2.2.2
    have hlen := log_bound_dyadic_cycle_approximation (n := n) (Nat.cast_nonneg κ) (Nat.cast_pos.2 hh) (Nat.cast_nonneg k) (Nat.cast_nonneg u)
      (by exact_mod_cast hk) (by simpa only [Nat.cast_mul] using hOffDiag)
    have hcard : Real.log (Fintype.card (Fin k → Fin (2 ^ u))) = k * u * Real.log 2 := by simp [mul_assoc]
    have hEImpl : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    rw [hcard]
    calc _ ≤ u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2)) + (u : ℝ) * n := by gcongr
      _ = u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1)) := by ring
      _ ≤ u * (n * β) := by gcongr
      _ = _ := by push_cast; rfl
  · calc _ ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := sum_bound_exists_top_gt _ x
      _ ≤ ∏ _s : LamDenseIsDenseLamData (κ * h), H ^ k := prod_le_prod₀ (fun _ _ => by positivity) fun s _ => (hP s _).2.2.1
      _ = _ := by simp

theorem push_eval_identity_log_identity_log_condition [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (hcoImpl : LoadDistCondition pos hm h)
    (hu : 300 ≤ u) (hJ0Impl : 0 < J) (hJImpl : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : LogIdentityLogCondition u J L H) {e b : ℝ}
    (hL : ArithmeticCondition L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    CardAccCondition θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) + 3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (tensorPower n (push hm (evalIdentityCutAndInteriorCoordinates κ (Fin (2 ^ u))))) (tensorPower n (tensorPower β (expLenUniv pos u))) := by
  set A := k * (κ * h) ^ 2 / 100 + 1 with hA
  obtain ⟨θ₁, Z, hZImpl⟩ := power_series_expand L hL (κ * h) k 1 A A θ
  obtain ⟨r, hr⟩ := exists_top_gt (Q := Fin (2 ^ u)) (a := κ) (h := h) (k := k) (j := 1) (n := n) (by omega)
  choose R hsum hR using fun τ : comapBoundZeroLeOneLe (κ * h) k 1 A A => push_identity_log_identity_log_condition hpos hh hcoImpl hu hJ0Impl hJImpl hH hβ hk hE τ.2
  let x : (Λ → Fin n → MvPolynomialMatrix κ → Fin (2 ^ u)) → MvPolynomialMatrix (κ * h) → Fin 1 → Fin k → Fin (2 ^ u) :=
    fun z e => r e fun i => z (hm (existsTop e)) i (existsTop e)
  refine ⟨comapBoundZeroLeOneLe (κ * h) k 1 A A × (LamDenseIsDenseLamData (κ * h) → Fin (u * k + 1)), inferInstance,
    fun t z => R t.1 t.2 fun e => x z e 0, fun _ => θ₁, fun z => Z (x z), ?_, fun t => ⟨?_, fun z => (hR _ _).2 _⟩,
    fun z => ?_⟩
  · have : Fintype.card (comapBoundZeroLeOneLe (κ * h) k 1 A A) ≤ ((k + 1) ^ 3) ^ (κ * h) ^ 2 := by
      rw [Fintype.card_coe]
      exact (card_le_univ _).trans_eq (by simp)
    rw [Nat.cast_le, Fintype.card_prod]
    exact Nat.mul_le_mul this (by simp)
  · refine MaxCondition.le_mul_of_one_le_right_zero_le_one ?_ (hR t.1 t.2).1
    exact MaxCondition.sub' (fun _ w e => r e (fun i => w i (existsTop e)) 0) fun _ => rfl
  · have h1 : tensorPower n (push hm (evalIdentityCutAndInteriorCoordinates κ (Fin (2 ^ u)))) z = tensorPower 1 (evalIdentityCutAndInteriorCoordinates (κ * h) (Fin k → Fin (2 ^ u))) (x z) :=
      hr fun e i => z (hm e) i e
    have h2 : ∑ τ ∈ comapBoundZeroLeOneLe (κ * h) k 1 A A,
        (integralInProof (X := fun _ _ => Fin k → Fin (2 ^ u)) (fun i => elimEqMatrix L (τ i)) (x z) : ℝ) =
        ∑ t : comapBoundZeroLeOneLe (κ * h) k 1 A A × (LamDenseIsDenseLamData (κ * h) → Fin (u * k + 1)), (R t.1 t.2 fun e => x z e 0 : ℝ) := by
      rw [Fintype.sum_prod_type, ← sum_coe_sort]
      refine sum_congr rfl fun τ _ => ?_
      simp [integralInProof, hsum τ]
    have h3 := hZImpl (x z)
    rw [one_mul, h2] at h3
    rw [h1, ← mul_sum]
    exact h3

theorem push_eval_identity [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (hcoImpl : ∀ h, 0 < h → LoadDistCondition pos hm h) (hu : 300 ≤ u) (hJ0Impl : 0 < J) (hJImpl : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (expDyadicCycleSpan : 1 ≤ H) (hH : LogIdentityLogCondition u J L H) (hL : ArithmeticCondition L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    MemExpCondition memConst (push hm (evalIdentityCutAndInteriorCoordinates κ (Fin (2 ^ u)))) (tensorPower β (expLenUniv pos u)) := by
  refine MemExpCondition.algebra_map_identity_approx (integral_exp_len.finrank_eq_submodule β) fun η hη => ?_
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  have hκ' : (20 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hlH : 0 ≤ Real.log H := Real.log_nonneg expDyadicCycleSpan
  obtain ⟨n₁, hn₁⟩ := log_le_mul_log_bound (16 * κ ^ 2) (3 * u) (by positivity) (by linarith) hη
  obtain ⟨n₂, hn₂⟩ := exp_bound_dyadic_cycle_approximation (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨n₀, hPowEqLeTransLogIdentityLogCondition, hE, h₁, h₂⟩ : ∃ n₀ : ℝ, 200 ≤ n₀ ∧ #(univ : Finset Λ).offDiag ≤ n₀ ∧ n₁ ≤ n₀ ∧ n₂ ≤ n₀ :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂), by simp, by simp, by simp, by simp⟩
  refine ⟨fun C => n₀ * C ^ 3, ⟨n₀, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  replace hn : n₀ * C ^ 3 ≤ n := hn
  have hC3 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have hn₀ : n₀ ≤ n := (le_mul_of_one_le_right (by linarith) (hC.trans hC3)).trans hn
  have shortLogBound : 200 * C ≤ n := le_trans (by gcongr) hn
  obtain ⟨h, pderivLogIdentityLogCondition, hCastNeZeroDistinctLogIdentityLogCondition⟩ : ∃ h : ℕ, C ≤ h ∧ (h : ℝ) ≤ 2 * C :=
    ⟨⌈C⌉₊, Nat.le_ceil C, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hC)]⟩
  have hh : 0 < h := by exact_mod_cast (show (0 : ℝ) < h by linarith)
  have hNatDegreeEqNatDegreeComp : 100 * h ≤ n := by exact_mod_cast (show (100 : ℝ) * h ≤ n by linarith)
  obtain ⟨k, hnk, hknImpl⟩ : ∃ k, n ≤ h * k ∧ h * k ≤ n + h :=
    ⟨n / h + 1, (Nat.lt_mul_div_succ n hh).le, by rw [mul_add, mul_one]; gcongr; exact Nat.mul_div_le n h⟩
  have hk2Impl : k ≤ 2 * n := le_trans (Nat.le_mul_of_pos_left k hh) (by omega)
  have hPowEqHk : (n : ℝ) ≤ h * k := by exact_mod_cast hnk
  have hSupportHouseEqByLogIdentityLogCondition : (h : ℝ) * k ≤ 2 * n := by exact_mod_cast (show h * k ≤ 2 * n by omega)
  have hN : ((k * (κ * h) ^ 2 : ℕ) : ℝ) = κ ^ 2 * (h * (h * k)) := by push_cast; ring
  refine (push_eval_identity_log_identity_log_condition hpos hh (hcoImpl h hh) hu hJ0Impl hJImpl hH hL hβ hnk (by omega)
    (by exact_mod_cast hE.trans hn₀) θ).mono ?_ ?_ ?_
  · refine pow_le_exp_log_bound (by omega) (by omega) hC ?_
    rw [hN]
    gcongr
    nlinarith
  · refine (finsupp_le_card (by omega) (by omega) hk2Impl).trans (Real.exp_le_exp.2 ?_)
    refine le_trans ?_ (hn₁ C hC n (le_trans (by gcongr) hn))
    have : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by nlinarith)
    push_cast
    calc _ ≤ 4 * (κ * (2 * C)) ^ 2 * Real.log (3 * u * n) := by gcongr
      _ = _ := by ring
  · rw [← pow_mul, ← Real.exp_log (zero_lt_one.trans_le expDyadicCycleSpan), ← Real.exp_nat_mul, Real.exp_le_exp, hN]
    refine le_trans ?_ (hn₂ n n.cast_nonneg (h₂.trans hn₀))
    calc _ ≤ κ ^ 2 * (2 * n * (2 * n)) * Real.log H := by gcongr; linarith
      _ = _ := by ring

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.OffDiagOneLtTwoTheory
