module

public import HiddenRuns.Word

@[expose] public section
noncomputable section
namespace HiddenRuns


def longPriceD (r : ℝ) := 1 / (1 + overlap r / bits r)
def longPriceT (r : ℝ) := 1 / (1 + overlap r / bits r + edge r)

theorem long_order {r : ℝ} (h : 3 ≤ r) :
    longPriceT r < longPriceD r := by
  have b : 0 < bits r := by linarith [(positive_data r h).2.2.2]
  have f : 0 < overlap r := by
    unfold overlap
    have u : 0 < r-1 := by linarith
    have v : 0 < 2*r-1 := by linarith
    positivity
  have e : 0 < edge r := div_pos (by linarith) (mul_pos (by linarith) b)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem condition_bound {γ L : ℝ} (lo : 1/12 ≤ γ) (hi : L ≤ 49/24)
    (c : γ ≤ L) : (L-γ)/(L+γ) ≤ 47/51 := by
  rw [div_le_iff₀ (by linarith : 0 < L+γ)]
  linarith

theorem iterate_norm {q R : ℝ} (q0 : 0 ≤ q) (e : ℕ → ℝ) (zero : e 0 ≤ R)
    (step : ∀ n, e (n+1) ≤ q * e n) (n : ℕ) : e n ≤ q^n*R := by
  induction n with
  | zero => simpa
  | succ n ih =>
    refine (step n).trans ?_
    apply (mul_le_mul_of_nonneg_left ih q0).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem roots_cancel {r : ℕ} (p f : ℝ) (h : 0 < r) :
    (r:ℝ) * (f/r * p^(r-1)) = f*p^(r-1) := by field_simp

theorem exponent_readout {r : ℕ} {p a c g : ℝ} (h : 0 < r) (p0 : 0 < p)
    (rem : |g - p^(r-1)*a| ≤ c*p^r) :
    |g/p^(r-1) - a| ≤ c*p := by
  have d : 0 < p^(r-1) := by positivity
  have e : p^r = p*p^(r-1) := by rw [← pow_succ', Nat.sub_add_cancel h]
  rw [div_sub' d.ne',abs_div,abs_of_pos d,div_le_iff₀ d]
  rw [e] at rem
  simpa [mul_assoc] using rem

end HiddenRuns
