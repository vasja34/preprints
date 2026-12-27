module
public import BinomialPredicates.Search
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section
namespace BinomialPredicates

def traceBill (price : ℕ → ℕ → ℕ) : QueryTrace → ℕ
  | [] => 0
  | (n, k) :: t => price n k + traceBill price t

def CheapOracle (price : ℕ → ℕ → ℕ) (A d : ℕ) : Prop :=
  ∀ n k, 2 ≤ n → k < 2 * n.minFac → price n k ≤ A * n.size ^ d

theorem trace_bill_append (t u : QueryTrace) (price : ℕ → ℕ → ℕ) :
    traceBill price (t ++ u) = traceBill price t + traceBill price u := by
  induction t with
  | nil => simp [traceBill]
  | cons x xs ih =>
    obtain ⟨m, k⟩ := x
    simp [traceBill, ih, Nat.add_assoc]

theorem trace_bill_le (price : ℕ → ℕ → ℕ) (A d n : ℕ) (h : CheapOracle price A d)
    (t : QueryTrace) (ht : TraceInRange n t) :
    traceBill price t ≤ t.length * (A * n.size ^ d) := by
  induction t with
  | nil => simp [traceBill]
  | cons x t ih =>
    obtain ⟨m, k⟩ := x
    obtain ⟨lo, hi, valid⟩ := ht (m, k) (List.mem_cons_self ..)
    have pm := h m k lo valid
    have small := Nat.size_le_size (show m ≤ n from hi)
    have a := le_trans pm (Nat.mul_le_mul_left A (Nat.pow_le_pow_left small d))
    have b := ih (fun y hy => ht y (List.mem_cons_of_mem _ hy))
    rw [traceBill, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add b a

/-- Conditional polynomial transfer with improved factor `2 * A`. -/
theorem conditional_poly_cost (s : Sensor) (hs : SafeValid s) (price : ℕ → ℕ → ℕ) (A d : ℕ)
    (cheap : CheapOracle price A d) (n : ℕ) (hn : 0 < n) :
    CorrectSharp n (factorSharp s n) ∧
      traceBill price (factorSharp s n).trace ≤ 2 * A * n.size ^ (d + 1) := by
  have z : CorrectSharp n (factorSharp s n) := run_factor_spec s hs _ _ hn le_rfl
  refine ⟨z, ?_⟩
  have h := trace_bill_le price A d n cheap _ z.2.2.2.1
  apply le_trans h
  have hlen : (factorSharp s n).trace.length ≤ 2 * n.size := by
    have := z.2.2.1
    omega
  calc
    _ ≤ (2 * n.size) * (A * n.size ^ d) := Nat.mul_le_mul_right _ hlen
    _ = 2 * A * n.size ^ (d + 1) := by rw [pow_succ]; ring

/-- Direct tariff paid by an arbitrary threshold tree on target `θ`: sum of queried thresholds `k`. -/
def ThresholdTree.directBill (θ : ℕ) : ThresholdTree → ℕ
  | .leaf _ => 0
  | .node k no yes => k + if θ ≤ k then yes.directBill θ else no.directBill θ

/-- Universal direct-tariff lower bound: ANY adaptive threshold tree that separates
    two targets `p < p'` must query some `k` with `p ≤ k < p'`, hence pays at least `p`. -/
theorem any_tree_direct_cost (t : ThresholdTree) (p p' : ℕ) (hlt : p < p')
    (hsep : t.eval p ≠ t.eval p') : p ≤ t.directBill p := by
  induction t with
  | leaf z => exact False.elim (hsep rfl)
  | node k no yes ihn ihy =>
    simp only [ThresholdTree.eval, ThresholdTree.directBill] at *
    by_cases h1 : p ≤ k
    · simp only [h1, ↓reduceIte]
      omega
    · have h2 : ¬ p' ≤ k := by omega
      simp only [h1, h2, ↓reduceIte] at hsep
      simp only [h1, ↓reduceIte]
      have := ihn hsep
      omega

theorem pow_two_ge_succ (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

theorem exp_beats_poly (d A : ℕ) : ∃ B : ℕ, ∀ r ≥ B, A * r ^ d < 2 ^ r := by
  induction d generalizing A with
  | zero =>
    refine ⟨A, fun r hr => ?_⟩
    rw [pow_zero, mul_one]
    have := pow_two_ge_succ r
    omega
  | succ d ih =>
    obtain ⟨B, hB⟩ := ih (A * 2 * 3 ^ d)
    refine ⟨2 * B + 2, fun r hr => ?_⟩
    let m := r / 2
    have a : B ≤ m := by unfold m; omega
    have b : r ≤ 3 * m := by unfold m; omega
    have c : r ≤ 2 * 2 ^ m := by have := pow_two_ge_succ m; unfold m at *; omega
    have e : 2 * m ≤ r := by unfold m; omega
    calc
      A * r ^ d.succ = A * r ^ d * r := by rw [pow_succ, mul_assoc]
      _ ≤ A * (3 * m) ^ d * (2 * 2 ^ m) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A (Nat.pow_le_pow_left b d)) c
      _ = A * 2 * 3 ^ d * m ^ d * 2 ^ m := by rw [mul_pow]; ring
      _ < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_right (hB m a) (by positivity)
      _ = 2 ^ (2 * m) := by rw [two_mul, pow_add]
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) e

theorem sweep_sharp_crosses (s : Sensor) (hs : SafeValid s) (n f t : ℕ) (hn : 2 ≤ n)
    (ht : 1 ≤ t) (lo : 2 ^ t ≤ n.minFac) (hi : n.minFac < 2 ^ (t + f)) :
    ∃ k, (n, k) ∈ (sweepSharp s n f t).qs ∧ n.minFac ≤ k := by
  induction f generalizing t with
  | zero => rw [Nat.add_zero] at hi; omega
  | succ f ih =>
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hk : 2 ^ (t + 1) - 1 < 2 * n.minFac := by rw [pow_succ]; omega
    have e := hs _ _ hn hk
    simp only [sweepSharp, askStep]
    split
    · exact ⟨_, List.mem_cons_self .., e.mp (by assumption)⟩
    · have hgt : 2 ^ (t + 1) ≤ n.minFac := by
        have a := mt e.mpr (by assumption)
        have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
        omega
      rw [show t + (f + 1) = t + 1 + f by omega] at hi
      obtain ⟨k, a, b⟩ := ih (t + 1) (by omega) hgt hi
      exact ⟨k, List.mem_cons_of_mem _ a, b⟩

theorem paid_ge_member (t : QueryTrace) (n k : ℕ) (h : (n, k) ∈ t) :
    k ≤ traceBill (fun _ i => i) t := by
  induction t with
  | nil => simp at h
  | cons x t ih =>
    obtain ⟨a, b⟩ := x
    rw [traceBill]
    rcases List.mem_cons.mp h with e | e
    · have : k = b := congrArg Prod.snd e
      omega
    · exact le_trans (ih e) (Nat.le_add_left _ _)

theorem locate_sharp_direct_cost (n : ℕ) (hn : 2 ≤ n) :
    n.minFac ≤ traceBill (fun _ i => i) (locateSharp binomSensor n).qs := by
  have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have hi : n.minFac < 2 ^ (1 + n.size) := by
    calc
      n.minFac ≤ n := Nat.minFac_le (by omega)
      _ < 2 ^ n.size := Nat.lt_size_self n
      _ ≤ 2 ^ (1 + n.size) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨k, a, b⟩ := sweep_sharp_crosses binomSensor binom_sensor_valid n n.size 1 hn le_rfl (by simpa using hp) hi
  exact le_trans b (paid_ge_member _ n k a)

theorem total_bill_ge_locate (n : ℕ) (hn : 2 ≤ n) :
    traceBill (fun _ i => i) (locateSharp binomSensor n).qs ≤
      traceBill (fun _ i => i) (factorSharp binomSensor n).trace := by
  unfold factorSharp
  have hp := Nat.size_pos.mpr (show 0 < n by omega)
  generalize h : n.size = f at *
  cases f with
  | zero => omega
  | succ j =>
    have hnot : ¬ n < 2 := not_lt.mpr hn
    simp only [runFactor, hnot, ↓reduceIte, trace_bill_append]
    exact Nat.le_add_right _ _

theorem semiprime_minfac (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (le : p ≤ q) :
    (p * q).minFac = p := by
  have h := Nat.minFac_prime (show p * q ≠ 1 by
    have a := hp.two_le
    have b := hq.two_le
    nlinarith)
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_mul_right p q))
  rcases h.dvd_mul.mp (p * q).minFac_dvd with l | r
  · exact ((Nat.prime_dvd_prime_iff_eq h hp).mp l).symm.le
  · exact le_trans le ((Nat.prime_dvd_prime_iff_eq h hq).mp r).symm.le

/-- Super-polynomial direct-tariff barrier on balanced semiprimes `p < q ≤ 2p`,
    simultaneously for `factorSharp binomSensor` and for ANY adaptive prime locator `T`. -/
theorem no_direct_poly (A d minbits : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ 2 * p ∧ minbits < (p * q).size ∧
      A * (p * q).size ^ d < traceBill (fun _ k => k) (factorSharp binomSensor (p * q)).trace ∧
      (∀ t : ThresholdTree, t.eval p ≠ t.eval q → A * (p * q).size ^ d < t.directBill p) := by
  obtain ⟨B, big⟩ := exp_beats_poly d (A * 5 ^ d)
  obtain ⟨p, pp, hp⟩ := Nat.exists_infinite_primes (2 ^ (B + minbits + 1))
  obtain ⟨q, hq, pq, qp⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have large := Nat.lt_size.mpr pp
  have pr := hp.two_le
  have ge : p ≤ p * q := by simpa using Nat.mul_le_mul_left p hq.pos
  have mem := Nat.size_le_size ge
  let r := p.size - 1
  have low : B ≤ r := by unfold r; omega
  have low' : p.size + (p.size + 1) ≤ 5 * r := by unfold r; omega
  have upper : (p * q).size ≤ 5 * r := by
    apply le_trans _ low'
    apply Nat.size_le.mpr
    rw [pow_add, pow_succ]
    have pe := Nat.lt_size_self p
    have qe : q < 2 ^ p.size * 2 := by omega
    exact Nat.mul_lt_mul_of_lt_of_lt pe qe
  have hpow_le_p : 2 ^ r ≤ p := Nat.lt_size.mp (show p.size - 1 < p.size by omega)
  have hmain : A * (p * q).size ^ d < p := by
    calc
      A * (p * q).size ^ d ≤ A * (5 * r) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _)
      _ = A * 5 ^ d * r ^ d := by rw [mul_pow, mul_assoc]
      _ < 2 ^ r := big r low
      _ ≤ p := hpow_le_p
  refine ⟨p, q, hp, hq, pq, qp, by omega, ?_, ?_⟩
  · have h2 : 2 ≤ p * q := by have := hq.two_le; nlinarith
    have hc := locate_sharp_direct_cost (p * q) h2
    rw [semiprime_minfac p q hp hq pq.le] at hc
    exact lt_of_lt_of_le hmain (le_trans hc (total_bill_ge_locate (p * q) h2))
  · intro t hsep
    exact lt_of_lt_of_le hmain (any_tree_direct_cost t p q pq hsep)

end BinomialPredicates
