module

public import BrownianNeighbours.Profile
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace BrownianNeighbours


def level (H : ℝ → ℝ) (n j v : ℝ) : ℤ := ⌊n * H (j/n) + v⌋

theorem endpoints {H : ℝ → ℝ} (f : admissible H) {n v : ℝ} (nn : 0 < n)
    (v0 : 0 ≤ v) (v1 : v < 1) : level H n 0 v = 0 ∧ level H n n v = 0 := by
  have hv := Int.floor_eq_zero_iff.mpr ⟨v0,v1⟩
  simp [level, f.1,f.2.1,div_self nn.ne',hv]

theorem no_debt {H : ℝ → ℝ} (f : admissible H) {n j v : ℝ} (nn : 0 < n)
    (v0 : 0 ≤ v) (j0 : 0 ≤ j) (jn : j ≤ n) : 0 ≤ level H n j v := by
  have w := f.2.2.1 (j/n) ⟨div_nonneg j0 nn.le,(div_le_one nn).mpr jn⟩
  exact Int.floor_nonneg.mpr (add_nonneg (mul_nonneg nn.le w) v0)

theorem one_jump {H : ℝ → ℝ} (f : admissible H) {n j : ℝ} (nn : 0 < n)
    (j0 : 0 ≤ j) (jn : j+1 ≤ n) (v : ℝ) : |level H n (j+1) v - level H n j v| ≤ 1 := by
  have m := f.2.2.2 (j/n) ((j+1)/n) (div_nonneg j0 nn.le)
    (div_le_div_of_nonneg_right (by linarith) nn.le) ((div_le_one nn).mpr jn)
  have a := mul_le_mul_of_nonneg_left (abs_le.mp m).1 nn.le
  have b := mul_le_mul_of_nonneg_left (abs_le.mp m).2 nn.le
  have u : n * ((j+1)/n - j/n) = 1 := by field_simp; ring
  rw [mul_neg,u] at a
  rw [u] at b
  have x := Int.floor_mono (show n * H (j/n) + v ≤ n * H ((j+1)/n) + v + 1 by linarith)
  have y := Int.floor_mono (show n * H ((j+1)/n) + v ≤ n * H (j/n) + v + 1 by linarith)
  rw [Int.floor_add_one] at x y
  unfold level
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem unit_alternatives {x y : ℤ} (u : |y-x| ≤ 1) :
    y = x + 1 ∨ y = x ∨ x = y + 1 := by
  obtain ⟨a,b⟩ := abs_le.mp u
  omega

theorem phase_partition (x v : ℝ) (a : 0 ≤ v) (b : v < 1) :
    ⌊x+v⌋ = if v < 1 - (x - (⌊x⌋:ℝ)) then ⌊x⌋ else ⌊x⌋+1 := by
  have u := Int.floor_le x
  have w := Int.lt_floor_add_one x
  split
  · apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

theorem unbiased_height (x : ℝ) :
    (1 - (x - (⌊x⌋:ℝ))) * (⌊x⌋:ℝ) + (x - (⌊x⌋:ℝ)) * ((⌊x⌋:ℝ)+1) = x := by ring

theorem prefix_height (h : ℕ → ℤ) (h0 : h 0 = 0) (j : ℕ) :
    ∑ i ∈ Finset.range j, (h (i+1) - h i) = h j := by
  rw [Finset.sum_range_sub,h0,sub_zero]

theorem separated_pair (i j q : ℕ) (ij : i < j) :
    (if i ≤ q then (1:ℤ) else 0) - (if j ≤ q then 1 else 0) =
      if i ≤ q ∧ q < j then 1 else 0 := by
  split_ifs <;> omega

theorem table_error {r k p : ℝ} (pos : 0 < k) (budget : r^2 ≤ p*(1-p)/k) :
    |r| / 2 ≤ 1/(4 * Real.sqrt k) := by
  have d := (le_div_iff₀ pos).mp budget
  have e : r^2 * k ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  have h : (|r| * Real.sqrt k)^2 ≤ (1/2:ℝ)^2 := by
    rw [mul_pow,sq_abs,Real.sq_sqrt pos.le]
    linarith
  apply (le_div_iff₀ (by positivity : 0 < 4*Real.sqrt k)).mpr
  have a : |r| * Real.sqrt k ≤ (1/2:ℝ) := by nlinarith
  linarith

end BrownianNeighbours
