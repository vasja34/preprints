-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.MemConst
import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.PowIffAdd
import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.ToFunEn
import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.Filter

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace ForAllDataTranscendentalCondition
open DyadicCycleBound

theorem pow_iff_add (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → NumberFieldLamCondition, Submodule.span NumberFieldLamCondition (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → NumberFieldLamCondition) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → NumberFieldLamCondition) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} :=
  UnusedVariablesUnusedSectionVarsTheory.pow_iff_add a

theorem sum_gt_hspan_cond {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
    {weierstrassCurveSubmodule : V → Type} (en : P → Bool → V)
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J : ℕ} (hJImpl : J ≤ 2 ^ w)
    (t : Fin J → (∀ v, weierstrassCurveSubmodule v) → ℤ) (s : Finset (Fin J)) (ht : ∀ j, SignTypeCondition en (fun _ => l) (t j)) :
    SignTypeCondition en (fun _ => l + w) (∑ j ∈ s, t j) :=
  UnusedVariablesUnusedSectionVarsTheory.sum_gt_hspan_cond hc hJImpl t s ht

private theorem exp_le_pow_hspan_cond {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ Real.exp 1 ^ (2 * m) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = Real.exp (2 * m) := by rw [← Real.exp_nat_mul]; simp

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P] {en : P → Bool → V}

open UnusedVariablesUnusedSectionVarsTheory in
private theorem card_in_proof_hspan_cond
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V)
    {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (hJImpl : J ≤ 2 ^ n)
    (h : SignTypeCardCondition (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J (tensorPower n (filterDyadicCycleApproximation π (Fin (2 ^ β))))
      (tensorPower n (edgeInProof en (Fin (2 ^ l))))) :
    MvPolynomialHouseExpHouseData (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (SignTypeCondition en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, e, Z, h⟩ := h
  let w : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) := fun x i => (w x.1 i, w x.2 i)
  choose t ht hA using fun j => exists_sum_of_injective (A j) fun _ => r
  have hgood : ∀ j, SignTypeCondition en (fun _ => l * n) (t j) := fun j =>
    pow_iff_edge_sign_type.2 ((ht j).equiv_of_card_eq_sum_equiv (by simp [pow_mul]))
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  have hzeroImpl : SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) en (fun _ => l * n) 0 :=
    pow_iff_edge_sign_type.2 edge_in_proof_edge_sign_type
  rw [show (C + C' + (l * Fintype.card P + 3)) * n = (C + (l * Fintype.card P + 3)) * n + C' * n by ring, add_one_mul]
  refine MvPolynomialHouseExpHouseData.acc_in_proof (J := 2 ^ n) (fun t s ht => sum_gt_hspan_cond en hc le_rfl t s ht) ?_
  refine valuation_condition_acc (b := l * n * Fintype.card P + n) hzeroImpl (by positivity) t hgood e
    (fun x => Z fun v => r (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) hJImpl fun x => ?_
  · exact le_trans (by split_ifs <;> simp) (one_le_pow₀ one_le_two)
  · refine (sum_le_card_nsmul _ _ _ fun j _ => (pow_iff_edge_sign_type.1 (hgood j)).eq_or_ne_abs_zero x).trans ?_
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, pow_add, mul_comm]
    gcongr
    exact_mod_cast hJImpl
  · have := h fun v => r (x v)
    simp only [hA, r, filter_identity_filter] at this
    simpa [filterDyadicCycleApproximation, apply_ite] using this

open UnusedVariablesUnusedSectionVarsTheory in
private theorem pow_bound_in_proof_hspan_cond
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V) {β l : ℕ}
    (h : MemExpCondition memConst (filterDyadicCycleApproximation π (Fin (2 ^ β))) (edgeInProof en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      MvPolynomialHouseExpHouseData (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0) (SignTypeCondition en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n)
        ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, h⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have hn0Impl : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs : (1 : ℝ) ≤ ((2 * (C + C') : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (C + C'))
  have hAddEqByHspanCond : f (2 * (C + C') : ℕ) ≤ n := by
    refine (hf _ hs).trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)).trans ?_)
    exact_mod_cast le_trans (by nlinarith [Nat.zero_le ((C + C') ^ 3)]) hn
  obtain ⟨J, hJImpl, A, e, Z, hA⟩ := h _ hs n hAddEqByHspanCond (1 / 2 ^ (C' * n))
  refine card_in_proof_hspan_cond hc π hC' hn0Impl (J := J) ?_ ⟨A, e, Z, fun x => (hA x).trans ?_⟩
  · rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at hJImpl
    exact_mod_cast hJImpl
  · refine le_trans (le_of_eq ?_) (exp_le_pow_hspan_cond (m := C' * n + C * n) (by positivity))
    push_cast
    ring_nf

end

theorem hspan_cond (h : ¬ MaxConditionLabelledTensor memConst) : SubmoduleSpanConditionDyadicCycleApproximation := by
  refine ⟨5, fun ν k₀ => ?_⟩
  set a := 2 * ν + k₀ + 1 with ha
  obtain ⟨g, hspanImpl, hexpImpl⟩ := pow_iff_add a
  have hD : 0 < 4 ^ a := by positivity
  have : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → NumberFieldLamCondition) × Fin (4 ^ a) → Bool → Fin (a * a) → NumberFieldLamCondition := fun p c => cond c (p.1 + g p.2) p.1
  have hc : ∀ S : (Fin (a * a) → NumberFieldLamCondition) → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v :=
    fun S hS => UnusedVariablesUnusedSectionVarsTheory.not_true_filter_false hD hexpImpl S fun u p => hS (u, p)
  choose n₀ hn₀ using fun π => pow_bound_in_proof_hspan_cond hc π (UnusedVariablesUnusedSectionVarsTheory.filter_in_proof_filter h en hexpImpl π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, hspanImpl, le_rfl, univ.sup n₀, _,
    fun C C' n hC hC' hn π => hn₀ π C C' n hC hC' (le_trans ?_ hn)⟩
  · rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · exact Nat.mul_le_mul_right _ (le_sup (mem_univ π))

end ForAllDataTranscendentalCondition

end ArithmeticProofFramework
