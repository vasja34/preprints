module

public import OneTail.Rank

@[expose] public section
noncomputable section
namespace OneTail

variable {ι : Type*}

/-- Weighted variance lost when one passes from separate increments to joint increments. -/
theorem allocate (s : Finset ι) (time h r : ι → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ r i) (bound : ∀ i ∈ s, r i ≤ h i)
    (unit : ∑ i ∈ s, time i ^ 2 * h i = 1) :
    let d := ∑ i ∈ s, time i ^ 2 * (h i-r i)
    d = 1 - ∑ i ∈ s, time i ^ 2 * r i ∧ 0 ≤ d ∧ d ≤ 1 := by
  have compare : ∑ i ∈ s, time i ^ 2 * r i ≤ ∑ i ∈ s, time i ^ 2 * h i :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (bound i hi) (sq_nonneg _))
  have good : 0 ≤ ∑ i ∈ s, time i ^ 2 * r i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (sq_nonneg _) (pos i hi))
  simp only [mul_sub, Finset.sum_sub_distrib, unit]
  constructor
  · trivial
  · constructor <;> linarith

theorem allocation_total (s : Finset ι) (a d : ι → ℝ) (S B : ℝ)
    (hs : S = ∑ i ∈ s, a i ^ 2)
    (hb : B = ∑ i ∈ s, a i ^ 2 * (1-d i)) :
    S - B = ∑ i ∈ s, a i ^ 2 * d i := by
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib] at hb
  linarith

theorem ordered_bound (s : Finset ι) (a d : ι → ℝ) (b E : ℝ)
    (lo : ∀ i ∈ s, b^2 ≤ a i ^ 2) (pos : ∀ i ∈ s, 0 ≤ d i)
    (cap : ∑ i ∈ s, a i ^ 2*d i ≤ E) : b^2 * ∑ i ∈ s, d i ≤ E := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (lo i hi) (pos i hi)).trans cap

/-- Squared version of the cost of all one-sided errors. -/
theorem envelope (s : Finset ι) (η d : ι → ℝ) (b E : ℝ)
    (point : ∀ i ∈ s, (4 * η i)^2 ≤ d i)
    (cost : b^2 * ∑ i ∈ s, d i ≤ E) :
    (4*b*∑ i ∈ s, η i)^2 ≤ (s.card : ℝ)*E := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => 4 * η i)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,←Finset.mul_sum] at cs
  have h := cs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum point)
    (Nat.cast_nonneg s.card))
  have t := mul_le_mul_of_nonneg_left h (sq_nonneg b)
  have u := mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg s.card)
  linarith

theorem budget (d B S R : ℝ) (total : B = S-d) (tail : R ≤ B) :
    d ≤ S-R := by linarith

theorem independence (d B S R : ℝ) (pos : 0 ≤ d)
    (total : B=S-d) (tail : R ≤ B) (hit : R=S) : d=0 := by linarith

end OneTail
