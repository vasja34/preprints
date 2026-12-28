module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace RankPrediction

variable {ι : Type*}

def pencil (s : Finset ι) (generic : ℝ) (k : ι → ℝ) := generic - ∑ i ∈ s, k i

theorem propagate (s : Finset ι) (k a w : ι → ℝ) (generic r e : ℝ)
    (hr : 0 < r) (he : 0 ≤ e) (degree : ∑ i ∈ s, w i ≤ r)
    (localErr : ∀ i ∈ s, |k i - a i| ≤ e * w i) :
    |pencil s generic k / r - pencil s generic a / r| ≤ e := by
  unfold pencil
  rw [←sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr,
    sub_sub_sub_cancel_left, abs_sub_comm, ←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, |k i - a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, e * w i := Finset.sum_le_sum localErr
    _ = e * ∑ i ∈ s, w i := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left degree he

theorem observe {s : Finset ι} {k : ι → ℝ} {g : ℝ} :
    g - pencil s g k = ∑ i ∈ s, k i := by unfold pencil; ring

theorem middle {x a b : ℝ} (hl : a ≤ x) (hr : x ≤ b) :
    |x - (a + b)/2| ≤ (b-a)/2 := by
  rw [abs_le]
  constructor <;> linarith

theorem separated {a b x e : ℝ} (left : |a-x| ≤ e) (right : |b-x| ≤ e) :
    |a-b| ≤ 2 * e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem three_cost {a b c e : ℝ} (mass : a + b + c ≤ 1)
    (ha : 1 - a ≤ e) (hb : 1 - b ≤ e) (hc : 1 - c ≤ e) :
    2/3 ≤ e := by linarith

theorem reservation (s : Finset ι) (k : ι → ℝ) {d e : ℝ}
    (mass : ∑ i ∈ s, k i ≤ 1) (ok : ∀ i ∈ s, 1 - k i ≤ d * e) :
    (s.card : ℝ) * (1 - d * e) ≤ 1 := by
  calc
    _ = ∑ _i ∈ s, (1 - d * e) := by simp [mul_sub]
    _ ≤ ∑ i ∈ s, k i := Finset.sum_le_sum (by intro i hi; linarith [ok i hi])
    _ ≤ _ := mass

theorem survivors {n d D e : ℝ} (scale : e * D = 1)
    (he : 0 < e) (gap : d ≤ D - 1) (hn : 0 ≤ n)
    (mass : n * (1-d*e) ≤ 1) :
    n ≤ D := by
  have h : e ≤ 1 - d * e := by nlinarith
  by_contra! hh
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem expected {α : Type*} (s : Finset α) (p w good : α → ℝ)
    {d η N cap : ℝ} (hd : 0 ≤ d) (hp : ∀ i ∈ s, 0 ≤ p i)
    (h : ∑ i ∈ s, p i = 1) (success : η*N ≤ ∑ i ∈ s, p i * good i)
    (count : ∀ i ∈ s, d*(good i - cap) ≤ w i) :
    d * (η*N-cap) ≤ ∑ i ∈ s, p i * w i := by
  calc
    _ ≤ d * ((∑ i ∈ s, p i * good i) - cap) :=
      mul_le_mul_of_nonneg_left (sub_le_sub success le_rfl) hd
    _ = ∑ i ∈ s, p i * (d*(good i-cap)) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h, one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (by intros; ring)
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (count i hi) (hp i hi))

end RankPrediction
