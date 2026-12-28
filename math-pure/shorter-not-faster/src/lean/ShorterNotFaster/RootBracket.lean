module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Radical-ray spirals, carry-bit bounds, and width-3 shared root brackets

Formalizes:
* Square-class rays `k = d * t^2`, radical scaling, logarithmic angle splitting, and irrational non-return
* Floor forcing on scaled intervals, unit carry-bit dichotomy, and segment balance
* Sharp width-3 enclosure `z ≤ x * y / H < z + 3` and unique / two-bucket confinement modulo bucket width `D`
-/

@[expose] public section

namespace ShorterNotFaster

theorem square_class (x y i j u v : ℕ) (hi : x = i * u ^ 2) (hj : y = j * v ^ 2) :
    x * y = (i * j) * (u * v) ^ 2 := by
  rw [hi, hj]
  ring

theorem radical_ray (t d n : ℝ) (ht : 0 ≤ t) :
    2 * Real.sqrt ((d * t ^ 2) * n) = t * (2 * Real.sqrt (d * n)) := by
  rw [show d * t ^ 2 * n = t ^ 2 * (d * n) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
  ring

theorem angle_split (i j x y : ℝ) (hi : 0 < i) (hj : 0 < j) (hx : 0 < x) (hy : 0 < y) :
    Real.log ((i * x ^ 2) / (j * y ^ 2)) = Real.log (i / j) + 2 * Real.log (x / y) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hi.ne' (by positivity),
      Real.log_mul hj.ne' (by positivity), Real.log_div hi.ne' hj.ne', Real.log_div hx.ne' hy.ne',
      Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem force_floor (x y l u t : ℝ) (k : ℤ) (ht : 0 < t)
    (hl : l ≤ x) (hu : x < u) (hl' : l ≤ y) (hu' : y < u)
    (ha : (k : ℝ) ≤ t * l) (hb : t * u ≤ (k : ℝ) + 1) :
    ⌊t * x⌋ = k ∧ ⌊t * y⌋ = k := by
  exact ⟨Int.floor_eq_iff.mpr ⟨ha.trans (mul_le_mul_of_nonneg_left hl ht.le),
    (mul_lt_mul_of_pos_left hu ht).trans_le hb⟩,
    Int.floor_eq_iff.mpr ⟨ha.trans (mul_le_mul_of_nonneg_left hl' ht.le),
    (mul_lt_mul_of_pos_left hu' ht).trans_le hb⟩⟩

theorem step_bit (x a : ℝ) (ha : 0 ≤ a) (hb : a < 1) :
    ⌊x + a⌋ - ⌊x⌋ = 0 ∨ ⌊x + a⌋ - ⌊x⌋ = 1 := by
  have h : ⌊x⌋ ≤ ⌊x + a⌋ := Int.floor_mono (by linarith)
  have g : ⌊x + a⌋ ≤ ⌊x⌋ + 1 := by
    have k : x + a < ((⌊x⌋ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.lt_floor_add_one x]
    have m := Int.floor_lt.mpr k
    omega
  omega

theorem segment_balance (a b t : ℝ) :
    ⌊a + t⌋ - ⌊a⌋ - (⌊b + t⌋ - ⌊b⌋) ≤ 1 := by
  have e : ((((⌊a + t⌋ - ⌊a⌋) - (⌊b + t⌋ - ⌊b⌋)) : ℤ) : ℝ) < 2 := by
    push_cast
    linarith [Int.floor_le (a + t), Int.lt_floor_add_one a, Int.floor_le b, Int.lt_floor_add_one (b + t)]
  have z : ⌊a + t⌋ - ⌊a⌋ - (⌊b + t⌋ - ⌊b⌋) < 2 := by exact_mod_cast e
  omega

theorem no_return (a : ℝ) (ha : Irrational a) (t : ℕ) (ht : t ≠ 0) (k : ℤ) :
    (t : ℝ) * a ≠ k := by
  intro h
  apply ha
  refine ⟨(k : ℚ) / t, ?_⟩
  push_cast
  apply (div_eq_iff (by exact_mod_cast ht : (t : ℝ) ≠ 0)).mpr
  rw [mul_comm, h]

theorem stretch_identity (a b x y : ℝ) :
    (a * x + b * y) ^ 2 - 4 * (a * b) * (x * y) = (a * x - b * y) ^ 2 := by
  ring

theorem union_of_tiles (s n a b : ℕ) :
    (s ≤ n ∧ n < s + a + b) ↔ (s ≤ n ∧ n < s + a) ∨ (s + a ≤ n ∧ n < s + a + b) := by
  omega

theorem modulo_tag (k n m : ℕ) (h : n % 12 = m % 12) : k * n % 12 = k * m % 12 := by
  rw [Nat.mul_mod k n, Nat.mul_mod k m, h]

theorem root_product (n k : ℝ) (hn : 0 ≤ n) :
    2 * Real.sqrt n * Real.sqrt k = 2 * Real.sqrt (n * k) := by
  rw [Real.sqrt_mul hn, mul_assoc]

theorem product_enclosure {a b x y H : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ x) (hy : b ≤ y)
    (h1 : x < a + 1) (h2 : y < b + 1) (h3 : a < H) (h4 : y < H) :
    a * b ≤ x * y ∧ x * y < a * b + 2 * H := by
  have y0 := hb.trans hy
  have l := mul_le_mul hx hy hb (ha.trans hx)
  have m := mul_le_mul_of_nonneg_right (le_of_lt h1) y0
  have n := mul_le_mul_of_nonneg_left (le_of_lt h2) ha
  exact ⟨l, by nlinarith only [m, n, h3, h4]⟩

theorem width_three_bracket {a b x y H z : ℝ} (hh : 0 < H)
    (bounds : a * b ≤ x * y ∧ x * y < a * b + 2 * H)
    (lo : z * H ≤ a * b) (hi : a * b < (z + 1) * H) :
    z ≤ x * y / H ∧ x * y / H < z + 3 := by
  refine ⟨(le_div_iff₀ hh).2 (lo.trans bounds.1), (div_lt_iff₀ hh).2 ?_⟩
  linarith [bounds.2]

theorem bucket_secure {q : ℤ} {z r D w : ℝ} (hd : 0 < D)
    (split : z = q * D + r) (hr : 0 ≤ r) (hs : r + 3 ≤ D)
    (hw : z ≤ w ∧ w < z + 3) : ⌊w / D⌋ = q := by
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ hd).mpr (by linarith [hw.1]),
         (div_lt_iff₀ hd).mpr (by linarith [hw.2])⟩

theorem bucket_two_choices {q : ℤ} {z r D w : ℝ} (hd : 3 ≤ D)
    (split : z = q * D + r) (hr : 0 ≤ r) (hs : r < D)
    (hw : z ≤ w ∧ w < z + 3) : ⌊w / D⌋ = q ∨ ⌊w / D⌋ = q + 1 := by
  have pos : 0 < D := by linarith
  have a : q ≤ ⌊w / D⌋ := Int.le_floor.mpr ((le_div_iff₀ pos).mpr (by linarith [hw.1]))
  have b : ⌊w / D⌋ < q + 2 := by
    apply Int.floor_lt.mpr
    push_cast
    exact (div_lt_iff₀ pos).mpr (by linarith [hw.2])
  omega

theorem test_square (n s : ℝ) (hs : 0 ≤ s) :
    s < Real.sqrt n ↔ s * s < n := by
  rw [← sq, Real.lt_sqrt hs]

theorem align_step {s t h j : ℕ} (eq : t = s + h * j) (ne : t ≠ s) :
    s + 1 ≤ t := by
  have : s ≤ t := by rw [eq]; omega
  omega

theorem right_edge (w first last s H : ℕ) (lower : w ≤ first * first)
    (lo : first ≤ s) (hi : s ≤ last) (bound : last * last < w + H) :
    w ≤ s * s ∧ s * s - w < H := by
  have a := Nat.mul_le_mul lo lo
  have b := Nat.mul_le_mul hi hi
  omega

theorem low_word (w y H : ℕ) (lt : y - w < H) :
    (y - w) % H = y - w :=
  Nat.mod_eq_of_lt lt

theorem join_interval {i start length more : ℕ} :
    (start ≤ i ∧ i < start + length + more) ↔
    (start ≤ i ∧ i < start + length) ∨ (start + length ≤ i ∧ i < start + length + more) := by
  omega

end ShorterNotFaster
