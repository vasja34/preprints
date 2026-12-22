module

public import Mathlib

@[expose] public section

/-! Finite unary threshold tests. No geometric axioms are needed here. -/

namespace HeightTest
namespace Grid

def ticks (N k : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ) * k) (N * k)

theorem size (N k : ℕ) : (ticks N k).card = 2 * N * k + 1 := by
  rw [ticks, Int.card_Icc, ← Int.toNat_natCast (2 * N * k + 1)]
  congr 1
  push_cast
  ring

theorem hit {N k : ℕ} (hk : 0 < k) {x y : ℝ} (hy : |y| ≤ N)
    (sep : 1 / (k : ℝ) < x - y) :
    ∃ j ∈ ticks N k, (j : ℝ) / k < x ∧ y ≤ (j : ℝ) / k := by
  have pos : 0 < (k : ℝ) := by exact_mod_cast hk
  let j := ⌈y * k⌉
  have m : y * k ≤ (j : ℝ) := Int.le_ceil _
  have n : (j : ℝ) < y * k + 1 := Int.ceil_lt_add_one _
  obtain ⟨l, r⟩ := abs_le.mp hy
  refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, (div_lt_iff₀ pos).mpr ?_, (le_div_iff₀ pos).mpr m⟩
  · have u := (mul_le_mul_of_nonneg_right l pos.le).trans m
    exact_mod_cast u
  · apply Int.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_right r pos.le
  · have t := (div_lt_iff₀ pos).mp sep
    linarith

theorem bound {N k : ℕ} (hk : 0 < k) {x y : ℝ} (hy : |y| ≤ N)
    (h : ∀ j ∈ ticks N k, (j : ℝ) / k < x → (j : ℝ) / k < y) :
    x - y ≤ 1 / (k : ℝ) := by
  by_contra! g
  obtain ⟨j, hj, l, r⟩ := hit hk hy g
  exact (h j hj l).not_ge r

/-- Both lists are counted with multiplicity, even for repeated questions. -/
def schedule {α : Type*} (xs : List α) (N k : ℕ) : List (α × ℤ) :=
  xs ×ˢ ((ticks N k).sort (· ≤ ·))

theorem cost {α : Type*} (xs ys : List α) (N k : ℕ) :
    (schedule (xs ++ ys) N k).length =
      (xs.length + ys.length) * (2 * N * k + 1) := by
  simp [schedule, List.length_product, size]

theorem covers {α : Type*} {xs : List α} {N k : ℕ} {u : α} {j : ℤ} :
    (u, j) ∈ schedule xs N k ↔ u ∈ xs ∧ j ∈ ticks N k := by
  simp [schedule]

theorem vanish {x : ℝ} (n : ℕ)
    (h : ∀ k : ℕ, 0 < k → x ≤ (n : ℝ) / k) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) / x)
  have pos : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have a := (le_div_iff₀ pos).mp (h k (by exact_mod_cast pos))
  have t := (div_lt_iff₀ hx).mp hk
  linarith

end Grid
end HeightTest
