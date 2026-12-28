module

public import IndependentGroups.Payment

@[expose] public section
noncomputable section
namespace IndependentGroups


theorem top_segment {U V T k m : ℝ} (excess : U ≤ T)
    (smallest : m*T ≤ k*V) (mass : 0 ≤ m) : m*U ≤ k*V :=
  (mul_le_mul_of_nonneg_left excess mass).trans smallest

theorem imbalance {U V k m a gap : ℝ} (kp : 0 ≤ k) (pos : 0 < a)
    (mass : 0 ≤ m) (order : m*U ≤ k*V) (cost : a*(V-U) ≤ m*gap) :
    (m-k)*a*(U+V) ≤ (m+k)*m*gap := by
  have h := add_nonneg mass kp
  have once := mul_le_mul_of_nonneg_left cost h
  have twice := mul_le_mul_of_nonneg_left order pos.le
  linarith

theorem cropped {n m q gap : ℝ} (h : 0 < q)
    (bound : (n-m)*q ≤ m*gap) : n-m ≤ m*gap/q := (le_div_iff₀ h).mpr bound

theorem exceptional {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (cut : ℝ) (C : ℝ) (cap : (∑ i ∈ s, |v i-1|) ≤ C) :
    ((s.filter fun i => cut < |v i-1|).card : ℝ) * cut ≤ C := by
  classical
  let b := s.filter (fun i => cut < |v i-1|)
  have first : ∑ _i ∈ b, cut ≤ ∑ i ∈ b, |v i-1| :=
    Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)
  have second := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
    (fun i => cut < |v i-1|) s) (fun i _ _ => abs_nonneg (v i-1))
  simpa [b] using first.trans (second.trans cap)

theorem root_error {q e : ℝ} (pos : 0 ≤ q) (h : |q^2-1| ≤ e) :
    |q-1| ≤ e := by
  rw [abs_le] at h ⊢
  constructor
  · by_cases hq : q ≤ 1
    · nlinarith
    · linarith
  · by_cases hq : 1 ≤ q
    · nlinarith
    · linarith

theorem rectangle {d₁ d₂ d e : ℝ} (triangle : d ≤ d₁+d₂) (nonnegative : 0 ≤ d)
    (a : d₁^2 ≤ 2*e) (b : d₂^2 ≤ 2*e) : 1-4*e ≤ 1-d^2/2 := by
  nlinarith [sq_nonneg (d₁-d₂), mul_self_le_mul_self nonnegative triangle]

theorem information_defect {k h I e : ℝ} (hk : 0 < k*h)
    (low : 1-4*e ≤ I/(k*h)) : k*h-I ≤ 4*e*k*h := by
  have w := (le_div_iff₀ hk).mp low
  linarith

end IndependentGroups
