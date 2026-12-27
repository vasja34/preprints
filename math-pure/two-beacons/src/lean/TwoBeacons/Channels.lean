module
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace TwoBeacons

/-!
# Orthogonal Character Channels, Lag-1 Readout, Conics, and Variance Barrier

Formalizes exact character separation over products of odd prime fields and
`ZMod (r * s)`, orthogonality of the two divisor-free channels `U` and `V`,
exact lag-1 factor readout `C_U(1) = -s`, `C_V(1) = -r`, conic point counts
`T(1) = (r - 1)(s - 1)` and `T(a) = (r - 1)(s + 1)`, and the exact sampling
variance identity `∑ (-N U(x) U(x + 1) - s)^2 = N (N^2 - 2 N s - s^2)`.
-/

open Finset
noncomputable section

section FieldProduct

variable {K L : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L]

/-- Lag-1 autocorrelation of the quadratic character over any odd finite field equals `-1`. -/
theorem lag (odd : ringChar K ≠ 2) :
    ∑ x : K, quadraticChar K x * quadraticChar K (x + 1) = -1 := by
  let e : K ≃ K := ((Equiv.addRight (1 : K)).trans (Equiv.inv K)).trans (Equiv.subLeft 1)
  have term (x : K) :
      quadraticChar K x * quadraticChar K (x + 1) =
        quadraticChar K (e x) - (if x = -1 then 1 else 0) := by
    change _ = quadraticChar K (1 - (x + 1)⁻¹) - _
    by_cases hx : x = -1
    · subst x
      simp
    · have hn : x + 1 ≠ 0 := fun h => hx (eq_neg_of_add_eq_zero_left h)
      simp only [hx, ↓reduceIte, sub_zero]
      rw [← map_mul]
      have t : x * (x + 1) = (1 - (x + 1)⁻¹) * (x + 1) ^ 2 := by
        field_simp
        ring
      rw [t, map_mul, map_pow, quadraticChar_sq_one hn, mul_one]
  simp_rw [term]
  rw [Finset.sum_sub_distrib, e.sum_comp (quadraticChar K), quadraticChar_sum_zero odd]
  simp

/-- Sum of squares of the lag-1 product `χ(x) χ(x + 1)` over any finite field equals `|K| - 2`. -/
theorem lag_sq_sum :
    ∑ x : K, (quadraticChar K x * quadraticChar K (x + 1)) ^ 2 = (Fintype.card K : ℤ) - 2 := by
  have hne : (0 : K) ≠ -1 := by
    intro h
    have : (1 : K) = 0 := by
      have := congrArg (fun t : K => t + 1) h
      simpa using this.symm
    exact one_ne_zero this
  have term (x : K) :
      (quadraticChar K x * quadraticChar K (x + 1)) ^ 2 =
        (1 : ℤ) - (if x = 0 then 1 else 0) - (if x = -1 then 1 else 0) := by
    by_cases hx0 : x = 0
    · subst hx0
      simp [hne]
    · by_cases hx1 : x = -1
      · subst hx1
        simp [hne.symm]
      · have hn1 : x + 1 ≠ 0 := fun h => hx1 (eq_neg_of_add_eq_zero_left h)
        simp only [hx0, hx1, ↓reduceIte]
        rw [mul_pow, quadraticChar_sq_one hx0, quadraticChar_sq_one hn1]
        ring
  simp_rw [term]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp
  ring

/-- Number of square roots of `x` in `K`. -/
def roots (x : K) : ℤ := ↑({y : K | y ^ 2 = x}.toFinset.card)

/-- Square-root multiplicity identity `roots x = χ_K(x) + 1`. -/
theorem roots_formula (o : ringChar K ≠ 2) (x : K) :
    roots x = quadraticChar K x + 1 := quadraticChar_card_sqrts o x

/-- Single-field conic sum `∑_x roots(x + 1) * roots(b * x) = |K| - χ_K(b)`. -/
theorem local_conic (o : ringChar K ≠ 2) (b : K) :
    ∑ x : K, roots (x + 1) * roots (b * x) = (Fintype.card K : ℤ) - quadraticChar K b := by
  have term (x : K) :
      roots (x + 1) * roots (b * x) =
        quadraticChar K b * (quadraticChar K x * quadraticChar K (x + 1)) +
        quadraticChar K (x + 1) + quadraticChar K b * quadraticChar K x + 1 := by
    simp only [roots_formula o, map_mul]
    ring
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, lag o, quadraticChar_sum_zero o]
  have hshift : ∑ x : K, quadraticChar K (x + 1) = 0 := by
    change ∑ x : K, quadraticChar K ((Equiv.addRight (1 : K)) x) = 0
    rw [Equiv.sum_comp, quadraticChar_sum_zero o]
  rw [hshift]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  ring

/-- Product-ring square-representation count `wave (x, y) = roots x * roots y`. -/
def wave (z : K × L) : ℤ := roots z.1 * roots z.2

/-- Scaled first channel `2 * U(z) = wave z + wave (a * z.1, b * z.2) - 2`. -/
def plusTwo (a : K) (b : L) (z : K × L) : ℤ :=
  wave z + wave (a * z.1, b * z.2) - 2

/-- Scaled second channel `2 * V(z) = wave z - wave (a * z.1, b * z.2) - 2 * J(z)`. -/
def minusTwo (a : K) (b : L) (z : K × L) : ℤ :=
  wave z - wave (a * z.1, b * z.2) - 2 * quadraticChar K z.1 * quadraticChar L z.2

variable (o : ringChar K ≠ 2) (v : ringChar L ≠ 2)
    {a : K} {b : L} (ha : quadraticChar K a = 1) (hb : quadraticChar L b = -1)
include o v ha hb

/-- Exact channel separation: `plusTwo` recovers `2 * χ_K` pointwise. -/
theorem split_plus (z : K × L) : plusTwo a b z = 2 * quadraticChar K z.1 := by
  simp only [plusTwo, wave, roots_formula o, roots_formula v, map_mul, ha, hb]
  ring

/-- Exact channel separation: `minusTwo` recovers `2 * χ_L` pointwise. -/
theorem split_minus (z : K × L) : minusTwo a b z = 2 * quadraticChar L z.2 := by
  simp only [minusTwo, wave, roots_formula o, roots_formula v, map_mul, ha, hb]
  ring

/-- Exact orthogonality of the two separated character channels. -/
theorem orthogonal : (∑ z : K × L, plusTwo a b z * minusTwo a b z) = 0 := by
  simp_rw [split_plus o v ha hb, split_minus o v ha hb]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, quadraticChar_sum_zero v, mul_zero, Finset.sum_const_zero]

/-- Exact lag-1 readout on the first channel: `∑ (2U)(z) (2U)(z + 1) = -4 |L|`. -/
theorem read_factor :
    ∑ z : K × L, plusTwo a b z * plusTwo a b (z + 1) = -4 * (Fintype.card L : ℤ) := by
  simp_rw [split_plus o v ha hb]
  rw [Fintype.sum_prod_type]
  simp only [Prod.fst_add, Prod.fst_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have f (x : K) : (Fintype.card L : ℤ) * (2 * quadraticChar K x * (2 * quadraticChar K (x + 1))) =
      4 * (Fintype.card L : ℤ) * (quadraticChar K x * quadraticChar K (x + 1)) := by ring
  simp_rw [f]
  rw [← Finset.mul_sum, lag o]
  ring

/-- Exact lag-1 readout on the second channel: `∑ (2V)(z) (2V)(z + 1) = -4 |K|`. -/
theorem read_factor_second :
    ∑ z : K × L, minusTwo a b z * minusTwo a b (z + 1) = -4 * (Fintype.card K : ℤ) := by
  simp_rw [split_minus o v ha hb]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Prod.snd_add, Prod.snd_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have f (y : L) : (Fintype.card K : ℤ) * (2 * quadraticChar L y * (2 * quadraticChar L (y + 1))) =
      4 * (Fintype.card K : ℤ) * (quadraticChar L y * quadraticChar L (y + 1)) := by ring
  simp_rw [f]
  rw [← Finset.mul_sum, lag v]
  ring

/-- Exact twisted conic count: `T(a) = (|K| - 1)(|L| + 1)`. -/
theorem conic_twist :
    ∑ z : K × L, wave (z + 1) * wave (a * z.1, b * z.2) =
      ((Fintype.card K : ℤ) - 1) * ((Fintype.card L : ℤ) + 1) := by
  have factor (z : K × L) :
      wave (z + 1) * wave (a * z.1, b * z.2) =
        (roots (z.1 + 1) * roots (a * z.1)) * (roots (z.2 + 1) * roots (b * z.2)) := by
    simp only [wave, Prod.fst_add, Prod.fst_one, Prod.snd_add, Prod.snd_one]
    ring
  simp_rw [factor]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, local_conic o a, local_conic v b, ha, hb]
  ring

omit o v ha hb

/-- Exact conic count without twist: `T(1) = (|K| - 1)(|L| - 1)`. -/
theorem conic_one (o : ringChar K ≠ 2) (v : ringChar L ≠ 2) :
    ∑ z : K × L, wave (z + 1) * wave z =
      ((Fintype.card K : ℤ) - 1) * ((Fintype.card L : ℤ) - 1) := by
  have factor (z : K × L) :
      wave (z + 1) * wave z =
        (roots (z.1 + 1) * roots (1 * z.1)) * (roots (z.2 + 1) * roots (1 * z.2)) := by
    simp only [wave, Prod.fst_add, Prod.fst_one, Prod.snd_add, Prod.snd_one, one_mul]
    ring
  simp_rw [factor]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, local_conic o 1, local_conic v 1, map_one, map_one]

omit [Field L] [DecidableEq L] in
/-- Exact integer variance identity for the single-point unbiased lag-1 estimator
`Ξ(z) = -N χ_K(z.1) χ_K(z.1 + 1)`: `∑_z (Ξ(z) - s)^2 = N (N^2 - 2 N s - s^2)`. -/
theorem lag_variance (o : ringChar K ≠ 2) :
    let r : ℤ := Fintype.card K
    let s : ℤ := Fintype.card L
    let n : ℤ := r * s
    ∑ z : K × L, (-n * (quadraticChar K z.1 * quadraticChar K (z.1 + 1)) - s) ^ 2 =
      n * (n ^ 2 - 2 * n * s - s ^ 2) := by
  intro r s n
  have expand (z : K × L) :
      (-n * (quadraticChar K z.1 * quadraticChar K (z.1 + 1)) - s) ^ 2 =
        n ^ 2 * (quadraticChar K z.1 * quadraticChar K (z.1 + 1)) ^ 2 +
        2 * n * s * (quadraticChar K z.1 * quadraticChar K (z.1 + 1)) + s ^ 2 := by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : ∑ x : K, s * (n ^ 2 * (quadraticChar K x * quadraticChar K (x + 1)) ^ 2) =
      s * n ^ 2 * (r - 2) := by
    have rew (x : K) :
        s * (n ^ 2 * (quadraticChar K x * quadraticChar K (x + 1)) ^ 2) =
          (s * n ^ 2) * (quadraticChar K x * quadraticChar K (x + 1)) ^ 2 := by ring
    simp_rw [rew]
    rw [← Finset.mul_sum, lag_sq_sum]
  have h2 : ∑ x : K, s * (2 * n * s * (quadraticChar K x * quadraticChar K (x + 1))) =
      s * (2 * n * s) * (-1) := by
    have rew (x : K) :
        s * (2 * n * s * (quadraticChar K x * quadraticChar K (x + 1))) =
          (s * (2 * n * s)) * (quadraticChar K x * quadraticChar K (x + 1)) := by ring
    simp_rw [rew]
    rw [← Finset.mul_sum, lag o]
  rw [h1, h2]
  simp only [r, s, n]
  ring

end FieldProduct

/-- Count all square roots in `ZMod m` without using any prime factorization. -/
def count {m : ℕ} [NeZero m] (x : ZMod m) : ℤ :=
  Fintype.card {y : ZMod m // y ^ 2 = x}

/-- Divisor-free first channel signal `2 * U(x) = R_1(x) + R_b(x) - 2` on `ZMod m`. -/
def signal {m : ℕ} [NeZero m] (b x : ZMod m) : ℤ :=
  count x + count (b * x) - 2

section ModSemiprime

variable {r s : ℕ} [Fact r.Prime] [Fact s.Prime]

/-- CRT factorization of square-root multiplicities on `ZMod (r * s)`. -/
theorem crt_count (cop : Nat.Coprime r s) (x : ZMod (r * s)) :
    count x = wave (ZMod.chineseRemainder cop x) := by
  let e := ZMod.chineseRemainder cop
  let φ : {y : ZMod (r * s) // y ^ 2 = x} ≃
      {y : ZMod r // y ^ 2 = (e x).1} × {z : ZMod s // z ^ 2 = (e x).2} :=
    (Equiv.subtypeEquiv e.toEquiv (q := fun z => z.1 ^ 2 = (e x).1 ∧ z.2 ^ 2 = (e x).2)
      (by
        intro y
        change (y ^ 2 = x) ↔ ((e y).1 ^ 2 = (e x).1 ∧ (e y).2 ^ 2 = (e x).2)
        rw [← e.injective.eq_iff, map_pow, Prod.ext_iff, Prod.pow_fst, Prod.pow_snd])).trans
          (Equiv.subtypeProdEquivProd
            (p := fun y : ZMod r => y ^ 2 = (e x).1)
            (q := fun z : ZMod s => z ^ 2 = (e x).2))
  unfold count wave roots
  rw [Fintype.card_congr φ, Fintype.card_prod, Nat.cast_mul, Set.toFinset_card, Set.toFinset_card]
  rfl

/-- Lag-1 autocorrelation of `plusTwo` transported through `ZMod.chineseRemainder`. -/
theorem read_mod (cop : Nat.Coprime r s) (ro : r ≠ 2) (so : s ≠ 2)
    (c : ZMod r) (d : ZMod s)
    (hc : quadraticChar (ZMod r) c = 1) (hd : quadraticChar (ZMod s) d = -1) :
    let e := ZMod.chineseRemainder cop
    ∑ x : ZMod (r * s), plusTwo c d (e x) * plusTwo c d (e (x + 1)) = -4 * (s : ℤ) := by
  intro e
  simp_rw [map_add, map_one]
  have rr : ringChar (ZMod r) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have ss : ringChar (ZMod s) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  exact (e.toEquiv.sum_comp (fun z => plusTwo c d z * plusTwo c d (z + 1))).trans
    (by rw [read_factor rr ss hc hd, ZMod.card])

/-- Direct divisor-free lag-1 factor readout on `ZMod (r * s)`:
`∑_x signal b x * signal b (x + 1) = -4 * s`. -/
theorem direct (cop : Nat.Coprime r s) (ro : r ≠ 2) (so : s ≠ 2)
    (b : ZMod (r * s))
    (hc : quadraticChar (ZMod r) (ZMod.chineseRemainder cop b).1 = 1)
    (hd : quadraticChar (ZMod s) (ZMod.chineseRemainder cop b).2 = -1) :
    ∑ x : ZMod (r * s), signal b x * signal b (x + 1) = -4 * (s : ℤ) := by
  have tr (x : ZMod (r * s)) :
      signal b x = plusTwo (ZMod.chineseRemainder cop b).1 (ZMod.chineseRemainder cop b).2
        (ZMod.chineseRemainder cop x) := by
    unfold signal
    rw [crt_count cop, crt_count cop, map_mul]
    rfl
  simp_rw [tr]
  exact read_mod cop ro so _ _ hc hd

/-- Direct divisor-free conic count without twist on `ZMod (r * s)`: `T(1) = (r - 1)(s - 1)`. -/
theorem conic_one_mod (cop : Nat.Coprime r s) (ro : r ≠ 2) (so : s ≠ 2) :
    ∑ x : ZMod (r * s), count (x + 1) * count x = ((r : ℤ) - 1) * ((s : ℤ) - 1) := by
  let e := ZMod.chineseRemainder cop
  have rr : ringChar (ZMod r) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have ss : ringChar (ZMod s) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have tr (x : ZMod (r * s)) : count (x + 1) * count x = wave (e x + 1) * wave (e x) := by
    rw [crt_count cop, crt_count cop, map_add, map_one]
  simp_rw [tr]
  exact (e.toEquiv.sum_comp (fun z => wave (z + 1) * wave z)).trans
    (by rw [conic_one rr ss, ZMod.card, ZMod.card])

/-- Direct divisor-free twisted conic count on `ZMod (r * s)`: `T(b) = (r - 1)(s + 1)`. -/
theorem conic_twist_mod (cop : Nat.Coprime r s) (ro : r ≠ 2) (so : s ≠ 2)
    (b : ZMod (r * s))
    (hc : quadraticChar (ZMod r) (ZMod.chineseRemainder cop b).1 = 1)
    (hd : quadraticChar (ZMod s) (ZMod.chineseRemainder cop b).2 = -1) :
    ∑ x : ZMod (r * s), count (x + 1) * count (b * x) = ((r : ℤ) - 1) * ((s : ℤ) + 1) := by
  let e := ZMod.chineseRemainder cop
  have rr : ringChar (ZMod r) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have ss : ringChar (ZMod s) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have tr (x : ZMod (r * s)) :
      count (x + 1) * count (b * x) = wave (e x + 1) * wave ((e b).1 * (e x).1, (e b).2 * (e x).2) := by
    rw [crt_count cop, crt_count cop, map_add, map_one, map_mul]
    rfl
  simp_rw [tr]
  exact (e.toEquiv.sum_comp
    (fun z => wave (z + 1) * wave ((e b).1 * z.1, (e b).2 * z.2))).trans
    (by rw [conic_twist rr ss hc hd, ZMod.card, ZMod.card])

end ModSemiprime
end
end TwoBeacons
