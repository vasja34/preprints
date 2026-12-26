module

public import SmithLayers.Panel

@[expose] public section

noncomputable section
namespace SmithLayers.Weighted
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Integral Finset
open scoped ENNReal

variable {n b : ℕ} {Z : Type} (f : ℕ → Z → ℤ)
  (bound : ∀ i, 0 < i → i ≤ n → ∀ z, (f i z).natAbs < 2^b)

theorem pascal_slots (r : ℕ) :
    (∑ i ∈ range (2*r+1), (i+1)) = (r+1)*(2*r+1) := by
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
  have e := sum_range_id_mul_two (2*r+1)
  rw [Nat.add_sub_cancel] at e
  nlinarith

theorem panel_slots (n : ℕ) (Z : Type) [Fintype Z] :
    Fintype.card (Pairs n × Tails Z) = (n+1).choose 2 * (3+Fintype.card Z) := by
  rw [Fintype.card_prod,pair_count,Fintype.card_sum,Fintype.card_fin]

theorem lead_limit (i : Tails Z) :
    (lead Z i).natAbs ≤ 2^(2*(n+1)+b) := by
  rcases i with i|i
  · fin_cases i <;> simp [lead]; exact Nat.one_le_two_pow
  simp [lead]

theorem binom_limit (i j r : ℕ) (e : i ≤ 2*r) : i.choose j ≤ 2^(2*r) :=
  (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) e)

include bound in
theorem tail_limit (i : Tails Z) (d : ℕ) (a : 0 < d) (e : d ≤ n) :
    (tail n f d i).natAbs ≤ 2^(2*(n+1)+b) := by
  rcases i with i|i
  · fin_cases i
    · simp [tail]
    · simp [tail]; exact Nat.one_le_two_pow
    simp [tail,last]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (bound d a e i).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem scaled_limit {m : ℕ} {x : ℤ}
    (a : m ≤ 2^(2*(n+1))) (c : x.natAbs ≤ 2^(2*(n+1)+b)) :
    (m • x).natAbs ≤ 2^(4*(n+1)+b) := by
  rw [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast,show 4*(n+1)+b = 2*(n+1)+(2*(n+1)+b)
    by omega,pow_add]
  exact Nat.mul_le_mul a c

include bound in
theorem panel_bits (t : Pairs n) (i : Tails Z) :
    (panel n f t i).natAbs.size ≤ 4*(n+1)+b+2 := by
  let d := t.fst.val + 1
  let j := t.snd.val
  have a : d ≤ n := t.fst.isLt
  have c : j ≤ n := (Nat.lt_succ_iff.mp t.snd.isLt).trans (Nat.le_of_lt t.fst.isLt)
  have u : (panel n f t i).natAbs ≤ 2^(4*(n+1)+b) + 2^(4*(n+1)+b) := by
    unfold panel
    split
    · rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
        (scaled_limit (binom_limit _ _ _ (by omega)) (lead_limit i))
        (scaled_limit (binom_limit _ _ _ le_rfl) (tail_limit f bound i d (Nat.succ_pos _) a)))
    rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      (scaled_limit (binom_limit _ _ _ (by omega)) (tail_limit f bound i d (Nat.succ_pos _) a))
      (scaled_limit (binom_limit _ _ _ (by omega)) (tail_limit f bound i j (Nat.pos_of_ne_zero (by assumption)) c)))
  rw [Nat.size_le,pow_add]
  have : 0 < 2^(4*(n+1)+b) := by positivity
  omega

end SmithLayers.Weighted
