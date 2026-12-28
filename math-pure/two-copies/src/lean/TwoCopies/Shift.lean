module

public import TwoCopies.Sectors

@[expose] public section
noncomputable section
namespace TwoCopies


theorem pairs (n : ℕ) (γ : ℝ) :
    (∑ i ∈ Finset.range n, (i : ℝ)*γ) = n*((n:ℝ)-1)*γ/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

theorem triangular (n : ℕ) (γ : ℝ) (z : ℕ → ℝ)
    (limit : ∀ i < n, z i ≤ (i:ℝ)*γ) :
    ∑ i ∈ Finset.range n, z i ≤ n*((n:ℝ)-1)*γ/2 := by
  rw [← pairs]
  exact Finset.sum_le_sum fun i hi => limit i (Finset.mem_range.mp hi)

theorem compare (a b x y c d : ℝ)
    (left : 0 ≤ a-x) (right : 0 ≤ b-y)
    (u : a-x ≤ c) (v : b-y ≤ c) (e : |x-y| ≤ d) : |a-b| ≤ c+d := by
  obtain ⟨_,_⟩ := abs_le.mp e
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem block_estimate (a b x y C n d γ : ℝ)
    (pos : 0 < n)
    (left : 0 ≤ n*a-x) (right : 0 ≤ n*b-y)
    (u : n*a-x ≤ C*(n*(n-1)*γ/2)) (v : n*b-y ≤ C*(n*(n-1)*γ/2))
    (e : |x-y| ≤ C*d) :
    |a-b| ≤ C*(d/n+(n-1)*γ/2) := by
  have h := compare _ _ _ _ _ _ left right u v e
  rw [← mul_sub, abs_mul, abs_of_pos pos] at h
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    _ ≤ _ := h
    _ = n * (C*(d/n+(n-1)*γ/2)) := by field_simp; ring

theorem rounded (n t d γ : ℝ)
    (pd : 0 ≤ d) (pg : 0 ≤ γ)
    (lo : t ≤ n) (hi : n-1 ≤ t) (opt : t^2*γ = 2*d) (pt : 0 < t) :
    d/n+(n-1)*γ/2 ≤ t*γ := by
  have k := div_le_div_of_nonneg_left pd pt lo
  have v : d/t = t*γ/2 := by
    rw [div_eq_iff pt.ne']
    linarith
  linarith [mul_le_mul_of_nonneg_right hi pg]

theorem scale_residual (w γ r d t : ℝ)
    (link : w^2*γ = r) (opt : t^2*γ = 2*d) :
    (w*(t*γ))^2 = 2*d*r := by
  rw [← link,← opt]
  ring

theorem combine (a b η r : ℝ)
    (algebraic : a^2 = η-r) (residual : b^2 = 2*r) :
    (a+b)^2 ≤ 3*η := by
  nlinarith [sq_nonneg (2*a-b)]

theorem bounded (η r : ℝ) (lo : 0 ≤ r) (hi : r ≤ η) :
    Real.sqrt (η-r) + Real.sqrt (2*r) ≤ Real.sqrt (3*η) := by
  have h := combine _ _ η r (Real.sq_sqrt (sub_nonneg.mpr hi)) (Real.sq_sqrt (by linarith))
  have p := Real.sq_sqrt (show 0 ≤ 3*η by linarith)
  nlinarith [Real.sqrt_nonneg (3*η)]

end TwoCopies
