module

public import ThreeMarks.Rank

@[expose] public section
noncomputable section
namespace ThreeMarks


def clip (e k : ℕ) := min e k

def inc (e k : ℕ) := clip e (k + 1) - clip e k

theorem layer_rule (e k : ℕ) : inc e k = if k < e then 1 else 0 := by
  unfold inc clip
  split <;> omega

theorem diminishing (e k : ℕ) : inc e (k+1) ≤ inc e k := by
  rw [layer_rule, layer_rule]
  split_ifs <;> omega

theorem telescoping (e K : ℕ) : ∑ i ∈ Finset.range K, inc e i = clip e K := by
  induction K with
  | zero => simp [clip]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold inc clip
    omega

theorem window_subtraction (e r k : ℕ) :
    clip e (k+r) - clip e r = clip (e-r) k := by unfold clip; omega

theorem left_shift (e r k : ℕ) :
    inc (e-r) k = inc e (k+r) := by
  rw [layer_rule,layer_rule]
  split_ifs <;> omega

theorem right_shift (e r k : ℕ) (late : r ≤ k) :
    inc (e+r) k = inc e (k-r) := by
  rw [layer_rule,layer_rule]
  split_ifs <;> omega

theorem cutoff (a b c i j k : ℕ) (bi : i ≤ b) (late : a+c+b ≤ k)
    (seen : inc (j+i) k ≠ 0) : max a c ≤ j := by
  rw [layer_rule] at seen
  split at seen <;> omega

theorem finite_mixture_shift {ι : Type*} (F : Finset ι)
    (weight : ι → ℝ) (e : ι → ℕ) (r k : ℕ) :
    ∑ i ∈ F, weight i * (inc (e i-r) k : ℝ) =
      ∑ i ∈ F, weight i * (inc (e i) (k+r) : ℝ) := by
  simp_rw [left_shift]

theorem separation_even_odd (j k : ℕ) :
    4 ^ j ≠ 2 * 4 ^ k := by
  have hj : 4^j = (2:ℕ)^(2*j) := by rw [pow_mul]; rfl
  have hk : 2*4^k = (2:ℕ)^(2*k+1) := by rw [pow_succ, pow_mul, mul_comm]; rfl
  rw [hj,hk]
  intro eq
  have h := (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective eq
  omega

theorem eventually_divisible (r j : ℕ) (h : r ≤ j) :
    2^r ∣ (4:ℕ)^j ∧ 2^r ∣ 2 * (4:ℕ)^j := by
  have first : 2^r ∣ (4:ℕ)^j := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  exact ⟨first,dvd_mul_of_dvd_right first _⟩

end ThreeMarks
