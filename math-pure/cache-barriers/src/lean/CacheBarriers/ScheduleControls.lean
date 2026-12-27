module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Horizon-Permutation Invariance, Quotient-Fiber Periodicity, and Modular Orbits

Formalizes Theorem 4(b):
- Fixed-horizon permutation invariance `horizon_invariance`, `unchanged_tail`, and
  `marked_rank`: reordering directions inside `[c + 1, H]` cannot alter whether a
  hit occurs by horizon `H` or the rank of any hit past `H`.
- Exact quotient/remainder fiber periodicity `shift_multiple`, `quotient_fiber`,
  and `remainder_fiber`: adding `m * d * t` (`k ∣ d`) leaves `(k*n mod m, ⌊n/k⌋ mod m, n mod k)`
  strictly unchanged.
- Invertible modular-orbit symmetry `orbit_admissible_iff`, `one_bank_reduction`,
  log-ratio chart Jacobian `log_chart_det` (`det = 2`), and division-free
  reciprocal descriptor bounds (`reciprocal_identity`, `bins_bound`, `bin_separation`).
-/

namespace CacheBarriers

section HorizonSchedule

variable {α : Type*}

/-- Move all items tagged `true` to the front of a window while preserving relative order. -/
def selectFirst (tag : α → Bool) (xs : List α) : List α :=
  xs.filter tag ++ xs.filter (fun x => !(tag x))

theorem select_first_length (tag : α → Bool) (xs : List α) :
    (selectFirst tag xs).length = xs.length := by
  unfold selectFirst
  rw [List.length_append]
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases ha : tag a <;> simp [List.filter, ha, Nat.succ_add, ← Nat.add_assoc, ih]

theorem select_first_mem (tag : α → Bool) (xs : List α) (a : α) :
    a ∈ selectFirst tag xs ↔ a ∈ xs := by
  cases h : tag a <;> simp [selectFirst, List.mem_filter, h]

def foundIn (ok : α → Prop) (xs : List α) : Prop := ∃ a, a ∈ xs ∧ ok a

/-- Reordering a fixed window preserves whether a hit occurs by the horizon. -/
theorem horizon_invariance (ok : α → Prop) (tag : α → Bool) (pre win : List α) :
    foundIn ok (pre ++ selectFirst tag win) ↔ foundIn ok (pre ++ win) := by
  simp only [foundIn, List.mem_append, select_first_mem]

def rankOrEnd (hit : α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => if hit x then 1 else rankOrEnd hit xs + 1

theorem skip_misses (hit : α → Bool) (xs ys : List α)
    (miss : ∀ a, a ∈ xs → hit a = false) :
    rankOrEnd hit (xs ++ ys) = xs.length + rankOrEnd hit ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := miss x (by simp)
    have ht : ∀ a, a ∈ xs → hit a = false := fun a ha => miss a (by simp [ha])
    simp [rankOrEnd, hx, ih ht, Nat.succ_add]

theorem unchanged_tail (hit tag : α → Bool) (pre win tail : List α)
    (miss : ∀ a, a ∈ pre ++ win → hit a = false) :
    rankOrEnd hit ((pre ++ selectFirst tag win) ++ tail) =
      rankOrEnd hit ((pre ++ win) ++ tail) := by
  have hm : ∀ a, a ∈ pre ++ selectFirst tag win → hit a = false := by
    intro a ha
    apply miss a
    simp only [List.mem_append, select_first_mem] at ha
    exact List.mem_append.mpr ha
  rw [skip_misses hit _ _ hm, skip_misses hit _ _ miss,
    List.length_append, select_first_length, List.length_append]

theorem marked_rank (hit : α → Bool) (pre failures rest : List α) (a : α)
    (m : ∀ x, x ∈ pre ++ failures → hit x = false) (h : hit a = true) :
    rankOrEnd hit ((pre ++ failures) ++ (a :: rest)) = pre.length + failures.length + 1 := by
  rw [skip_misses hit _ _ m, List.length_append]
  simp [rankOrEnd, h]

end HorizonSchedule

/-! ### Quotient-fiber periodicity -/

theorem shift_multiple (n m k c : ℕ) :
    k * (n + m * c) % m = k * n % m := by
  rw [show k * (n + m * c) = k * n + m * (k * c) by ring, Nat.add_mul_mod_self_left]

theorem quotient_fiber (n m k d t : ℕ) (hk : 0 < k) (hd : k ∣ d) :
    ((n + m * d * t) / k) % m = (n / k) % m := by
  obtain ⟨b, hb⟩ := hd
  rw [hb, show n + m * (k * b) * t = n + k * (m * (b * t)) by ring,
    Nat.add_mul_div_left _ _ hk, Nat.add_mul_mod_self_left]

theorem remainder_fiber (n m k d t : ℕ) (hd : k ∣ d) :
    (n + m * d * t) % k = n % k := by
  obtain ⟨b, hb⟩ := hd
  rw [hb, show n + m * (k * b) * t = n + k * (m * (b * t)) by ring, Nat.add_mul_mod_self_left]

/-! ### Invertible modular-orbit symmetry and division-free addressing -/

section FieldOrbits

variable {K : Type*} [Field K]

/-- A sum `s` is admissible for product `w` in `K` if there exist `x, y ∈ K` (not both zero)
    with `x * y = w` and `x + y = s`. -/
def admissible (w s : K) : Prop :=
  ∃ x y : K, x * y = w ∧ x + y = s ∧ (x ≠ 0 ∨ y ≠ 0)

theorem orbit_flip (x y : K) : (x * y, x + y) = (y * x, y + x) := by
  rw [mul_comm x, add_comm x]

theorem orbit_forward (w s a : K) (ha : a ≠ 0) (h : admissible w s) :
    admissible (a ^ 2 * w) (a * s) := by
  obtain ⟨x, y, hp, hs, hz⟩ := h
  refine ⟨a * x, a * y, ?_, ?_, ?_⟩
  · rw [← hp]; ring
  · rw [← hs]; ring
  · exact hz.imp (mul_ne_zero ha) (mul_ne_zero ha)

theorem orbit_admissible_iff (w s a : K) (ha : a ≠ 0) :
    admissible (a ^ 2 * w) (a * s) ↔ admissible w s := by
  constructor
  · intro h
    have u := orbit_forward _ _ a⁻¹ (inv_ne_zero ha) h
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul,
      ← mul_assoc, inv_mul_cancel₀ ha, one_mul] at u
    exact u
  · exact orbit_forward w s a ha

/-- Any invertible step `h` reduces to a single unit-step admissibility bank. -/
theorem one_bank_reduction (w s i h : K) (hh : h ≠ 0) :
    admissible w (s + h * i) ↔ admissible ((h⁻¹) ^ 2 * w) (h⁻¹ * s + i) := by
  have e : h⁻¹ * (s + h * i) = h⁻¹ * s + i := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
  rw [← e, orbit_admissible_iff _ _ _ (inv_ne_zero hh)]

theorem orbit_compose (w s a b : K) :
    (b ^ 2 * (a ^ 2 * w), b * (a * s)) = ((b * a) ^ 2 * w, (b * a) * s) := by
  simp only [mul_pow, mul_assoc]

end FieldOrbits

/-- Determinant of the Jacobian for the `(product, log-ratio)` chart equals `2`. -/
theorem log_chart_det (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    q * (1 / q) - p * (-1 / p) = 2 := by
  field_simp; ring

theorem dual_clock (k n : ℝ) (hk : 0 < k) (_hn : 0 ≤ n) :
    Real.sqrt (k * n) = k * Real.sqrt (n / k) := by
  calc
    Real.sqrt (k * n) = Real.sqrt (k ^ 2 * (n / k)) := by congr 1; field_simp
    _ = k * Real.sqrt (n / k) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]

theorem reciprocal_identity (m c a S x q r e : ℤ) (hc : m * c = a * S + e)
    (hx : x * a = m * q + r) :
    m * (x * c - q * S) = r * S + x * e := by
  linear_combination x * hc + S * hx

theorem bins_bound (m r z error : ℝ) (hm : 0 < m) (hr : 0 ≤ r) (lt : r + 1 ≤ m)
    (small : m < 512) (he : 0 ≤ error) (he' : error < m / 512) (eq : m * z = r + error) :
    0 ≤ z ∧ z < 1 ∧ r / m ≤ z ∧ z < r / m + 1 / 512 := by
  have lo : r / m ≤ z := (div_le_iff₀ hm).2 (by nlinarith)
  have hi : z < r / m + 1 / 512 := by
    apply (mul_lt_mul_iff_of_pos_left hm).mp
    rw [mul_add, mul_div_cancel₀ _ hm.ne']
    linarith
  exact ⟨le_trans (div_nonneg hr hm.le) lo, (mul_lt_mul_iff_of_pos_left hm).mp (by nlinarith), lo, hi⟩

theorem bin_separation (x y r s m T j : ℝ) (hm : 0 < m) (_ht : 0 < T)
    (spacing : 1 / T + 1 / 512 ≤ 1 / m) (gap : r + 1 ≤ s)
    (hx : x < r / m + 1 / 512) (hy : s / m ≤ y)
    (lx : j / T ≤ x) (uy : y < (j + 1) / T) : False := by
  have ab := div_le_div_of_nonneg_right gap hm.le
  rw [add_div] at ab uy
  linarith

end CacheBarriers
