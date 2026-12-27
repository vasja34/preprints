module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace DensityBarriers

/-- A single isolated beacon in two halves puts mass 1 in one half and 0 in the other. -/
theorem detail (l r : ℕ) (h : l + r = 1) :
    (l = 1 ∧ r = 0) ∨ (l = 0 ∧ r = 1) := by omega

/-- Haar detail indicator on `[a, b)` split at `m`: `+1` left of `m`, `-1` right of `m`. -/
theorem isolation (a b m j : ℕ) (h : a ≤ j ∧ j < b) :
    (if a ≤ j ∧ j < m then (1 : ℤ) else 0) - (if m ≤ j ∧ j < b then 1 else 0)
    = (if j < m then 1 else -1) := by split_ifs <;> omega

/-- Opposite half-turn exclusion for angular super-resolution. -/
theorem opposite (x y z d : ℤ) (gap : y - x = 2 * d)
    (lo : z < x + d) (hi : y - d < z) : False := by omega

/-- Flatness arithmetic: two masses in `[k, k + t]` differ by at most `t` and sum to at least `2*k`. -/
theorem flat (l r k t : ℕ) (hl : k ≤ l ∧ l ≤ k + t) (hr : k ≤ r ∧ r ≤ k + t) :
    l ≤ r + t ∧ r ≤ l + t ∧ 2 * k ≤ l + r := by omega

/-- True low bits preserved under multiples of `s`: `c = j + s*t` implies `c % s = j % s`. -/
theorem true_bits (j c t s : ℕ) (e : c = j + s * t) : c % s = j % s := by
  rw [e, Nat.add_mul_mod_self_left]

/-- Dyadic branch lifting: knowing `x % t = a` leaves exactly two candidates modulo `2*t`. -/
theorem dyadic (x a t : ℕ) (eq : x % t = a) (ht : 0 < t) :
    x % (2 * t) = a ∨ x % (2 * t) = a + t := by
  have h : x % (2 * t) % t = a := by rw [Nat.mod_mod_of_dvd x (dvd_mul_left t 2), eq]
  have hh := Nat.mod_lt x (by omega : 0 < 2 * t)
  by_cases e : x % (2 * t) < t
  · rw [Nat.mod_eq_of_lt e] at h
    exact .inl h
  · rw [Nat.mod_eq_sub_mod (by omega : t ≤ x % (2 * t)),
        Nat.mod_eq_of_lt (by omega : x % (2 * t) - t < t)] at h
    omega

/-- Segment mass of a nonnegative map `W` on `[a, a + len)`. -/
def segSum (W : ℕ → ℕ) (a len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, W (a + i)

theorem seg_sum_add (W : ℕ → ℕ) (a m n : ℕ) :
    segSum W a (m + n) = segSum W a m + segSum W (a + m) n := by
  unfold segSum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_assoc]

theorem seg_sum_mono_len (W : ℕ → ℕ) (a m n : ℕ) (h : m ≤ n) :
    segSum W a m ≤ segSum W a n := by
  have heq : n = m + (n - m) := by omega
  rw [heq, seg_sum_add]
  exact Nat.le_add_right _ _

/-- Any period-length window of a `P`-periodic map has the exact same mass `segSum W 0 P`. -/
theorem periodic_seg_period (W : ℕ → ℕ) (P : ℕ) (hP : ∀ j, W (j + P) = W j) (a : ℕ) :
    segSum W a P = segSum W 0 P := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h1 : segSum W a (P + 1) = segSum W a P + W (a + P) := by
      unfold segSum
      rw [Finset.sum_range_succ]
    have h2 : segSum W a (1 + P) = W a + segSum W (a + 1) P := by
      rw [seg_sum_add]
      unfold segSum
      simp
    rw [show P + 1 = 1 + P by omega] at h1
    rw [hP a] at h1
    omega

theorem periodic_seg_mul (W : ℕ → ℕ) (P : ℕ) (hP : ∀ j, W (j + P) = W j) (a k : ℕ) :
    segSum W a (k * P) = k * segSum W 0 P := by
  induction k with
  | zero => simp [segSum]
  | succ k ih =>
    rw [Nat.succ_mul, seg_sum_add, ih, periodic_seg_period W P hP (a + k * P)]
    ring

/-- Periodic-window enclosure: on any interval of length `h`, mass lies in `[k*T, (k+1)*T]` with `k = h / P`. -/
theorem periodic_window_bounds (W : ℕ → ℕ) (P a h : ℕ) (hPpos : 0 < P)
    (hP : ∀ j, W (j + P) = W j) :
    (h / P) * segSum W 0 P ≤ segSum W a h ∧
    segSum W a h ≤ (h / P + 1) * segSum W 0 P := by
  have hdecomp : h = (h / P) * P + h % P := by
    have := Nat.div_add_mod h P
    linarith
  have hrem : h % P ≤ P := (Nat.mod_lt h hPpos).le
  constructor
  · calc (h / P) * segSum W 0 P
        = segSum W a ((h / P) * P) := (periodic_seg_mul W P hP a (h / P)).symm
      _ ≤ segSum W a h := seg_sum_mono_len W a ((h / P) * P) h (by omega)
  · calc segSum W a h
        = segSum W a ((h / P) * P + h % P) := by rw [← hdecomp]
      _ = segSum W a ((h / P) * P) + segSum W (a + (h / P) * P) (h % P) := seg_sum_add _ _ _ _
      _ ≤ segSum W a ((h / P) * P) + segSum W (a + (h / P) * P) P :=
          Nat.add_le_add_left (seg_sum_mono_len W _ _ _ hrem) _
      _ = (h / P) * segSum W 0 P + segSum W 0 P := by
          rw [periodic_seg_mul W P hP a (h / P), periodic_seg_period W P hP (a + (h / P) * P)]
      _ = (h / P + 1) * segSum W 0 P := by ring

/-- Exact Haar resolution flatness: for `k ≥ 1` full periods and `T > 0`, `|L - R| / (L + R) ≤ 1 / (2 * k)`. -/
theorem haar_ratio_bound (W : ℕ → ℕ) (P a b h : ℕ) (hPpos : 0 < P)
    (hP : ∀ j, W (j + P) = W j)
    (hk : 0 < h / P) (hT : 0 < segSum W 0 P) :
    let L : ℚ := segSum W a h
    let R : ℚ := segSum W b h
    |L - R| / (L + R) ≤ 1 / (2 * ((h / P : ℕ) : ℚ)) := by
  dsimp only
  have hL := periodic_window_bounds W P a h hPpos hP
  have hR := periodic_window_bounds W P b h hPpos hP
  set k := h / P
  set T := segSum W 0 P
  have hflat := flat (segSum W a h) (segSum W b h) (k * T) T
    ⟨hL.1, by nlinarith [hL.2]⟩ ⟨hR.1, by nlinarith [hR.2]⟩
  have hkQ : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have hTQ : (0 : ℚ) < T := Nat.cast_pos.mpr hT
  have hsumQ : (2 : ℚ) * (k : ℚ) * (T : ℚ) ≤ (segSum W a h : ℚ) + (segSum W b h : ℚ) := by
    exact_mod_cast (show 2 * k * T ≤ segSum W a h + segSum W b h by nlinarith [hflat.2.2])
  have hsum_pos : (0 : ℚ) < (segSum W a h : ℚ) + (segSum W b h : ℚ) := by nlinarith
  have hdiffQ : |(segSum W a h : ℚ) - (segSum W b h : ℚ)| ≤ (T : ℚ) := by
    rw [abs_le]
    have h1 : (segSum W a h : ℚ) ≤ (segSum W b h : ℚ) + (T : ℚ) := by exact_mod_cast hflat.1
    have h2 : (segSum W b h : ℚ) ≤ (segSum W a h : ℚ) + (T : ℚ) := by exact_mod_cast hflat.2.1
    constructor <;> linarith
  rw [div_le_div_iff₀ hsum_pos (by positivity : (0 : ℚ) < 2 * (k : ℚ))]
  calc |(segSum W a h : ℚ) - (segSum W b h : ℚ)| * (2 * (k : ℚ))
      ≤ (T : ℚ) * (2 * (k : ℚ)) := mul_le_mul_of_nonneg_right hdiffQ (by positivity)
    _ = (2 : ℚ) * (k : ℚ) * (T : ℚ) := by ring
    _ ≤ 1 * ((segSum W a h : ℚ) + (segSum W b h : ℚ)) := by linarith

/-- Count of integers in `[0, n)` satisfying `a ≤ x < b`. -/
theorem sum_range_interval (n a b : ℕ) :
    (∑ x ∈ Finset.range n, if a ≤ x ∧ x < b then (1 : ℕ) else 0) = min n b - min n a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

/-- Exact total-variation numerator between two adjacent uniform halves of length `h` (`r = h % P`) modulo `P`. -/
theorem uniform_half_tv_count (P r : ℕ) (hr : r < P) :
    (∑ x ∈ Finset.range P,
      Int.natAbs ((if x < r then (1 : ℤ) else 0) -
                  (if (x + P - r) % P < r then (1 : ℤ) else 0))) =
    2 * min r (P - r) := by
  have hterm : ∀ x ∈ Finset.range P,
      Int.natAbs ((if x < r then (1 : ℤ) else 0) -
                  (if (x + P - r) % P < r then (1 : ℤ) else 0)) =
      (if x < r ∧ ¬ ((x + P - r) % P < r) then 1 else 0) +
      (if ¬ (x < r) ∧ ((x + P - r) % P < r) then 1 else 0) := by
    intro x _
    by_cases h1 : x < r <;> by_cases h2 : (x + P - r) % P < r <;> simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  by_cases h2r : 2 * r ≤ P
  · have hleft : ∀ x ∈ Finset.range P,
        (if x < r ∧ ¬ ((x + P - r) % P < r) then (1 : ℕ) else 0) =
        if 0 ≤ x ∧ x < r then 1 else 0 := by
      intro x hx
      have hxP : x < P := Finset.mem_range.mp hx
      by_cases h1 : x < r
      · have hmod : (x + P - r) % P = x + P - r := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : ¬ (x + P - r < r) := by omega
        simp [h1, this]
      · simp [h1]
    have hright : ∀ x ∈ Finset.range P,
        (if ¬ (x < r) ∧ ((x + P - r) % P < r) then (1 : ℕ) else 0) =
        if r ≤ x ∧ x < 2 * r then 1 else 0 := by
      intro x hx
      have hxP : x < P := Finset.mem_range.mp hx
      by_cases h1 : x < r
      · have : ¬ (r ≤ x ∧ x < 2 * r) := by omega
        simp [h1, this]
      · have hmod : (x + P - r) % P = x - r := by
          have : x + P - r = (x - r) + P := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : (x - r < r) ↔ (r ≤ x ∧ x < 2 * r) := by omega
        simp [h1, this]
    rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright,
        sum_range_interval, sum_range_interval]
    omega
  · have hleft : ∀ x ∈ Finset.range P,
        (if x < r ∧ ¬ ((x + P - r) % P < r) then (1 : ℕ) else 0) =
        if 2 * r - P ≤ x ∧ x < r then 1 else 0 := by
      intro x hx
      have hxP : x < P := Finset.mem_range.mp hx
      by_cases h1 : x < r
      · have hmod : (x + P - r) % P = x + P - r := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : ¬ (x + P - r < r) ↔ (2 * r - P ≤ x) := by omega
        simp [h1, this]
      · simp [h1]
    have hright : ∀ x ∈ Finset.range P,
        (if ¬ (x < r) ∧ ((x + P - r) % P < r) then (1 : ℕ) else 0) =
        if r ≤ x ∧ x < P then 1 else 0 := by
      intro x hx
      have hxP : x < P := Finset.mem_range.mp hx
      by_cases h1 : x < r
      · have : ¬ (r ≤ x ∧ x < P) := by omega
        simp [h1, this]
      · have hmod : (x + P - r) % P = x - r := by
          have : x + P - r = (x - r) + P := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : x - r < r := by omega
        simp [h1, this, hxP]
    rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl hright,
        sum_range_interval, sum_range_interval]
    omega

/-- Exact uniform-half total variation distance `min(r, P - r) / h`. -/
theorem uniform_half_tv (P h : ℕ) (hP : 0 < P) (hh : 0 < h) :
    let r := h % P
    (((∑ x ∈ Finset.range P,
      Int.natAbs ((if x < r then (1 : ℤ) else 0) -
                  (if (x + P - r) % P < r then (1 : ℤ) else 0))) : ℕ) : ℚ) / (2 * (h : ℚ)) =
    ((min r (P - r) : ℕ) : ℚ) / (h : ℚ) := by
  dsimp only
  rw [uniform_half_tv_count P (h % P) (Nat.mod_lt h hP)]
  push_cast
  have hhQ : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hh)
  field_simp [hhQ]

end DensityBarriers
