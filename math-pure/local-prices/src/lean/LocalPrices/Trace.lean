module

public import LocalPrices.Steps

@[expose] public section
noncomputable section
namespace LocalPrices

/-- Convexity of the block cost, directly on two trace coordinates. -/
theorem block_mono (z m a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (mid : a*t ≤ (a+b)*m) (high : m ≤ z) :
    m^2/a+(t-m)^2/b ≤ z^2/a+(t-z)^2/b := by
  have h : 0 ≤ (z-m)*((a+b)*(z+m)-2*a*t) :=
    mul_nonneg (sub_nonneg.mpr high) (by nlinarith)
  field_simp
  linarith

theorem chord_lower (x u l h : ℝ) (v : x^2 ≤ u) (out : x ≤ l ∨ h ≤ x)
    (low : l ≤ h) : (l+h)*x-l*h ≤ u := by
  rcases out with a | a
  · nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr (a.trans low))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (low.trans a)) (sub_nonneg.mpr a)]

theorem mix_trace {ι : Type*} (s : Finset ι) (p first second : ι → ℝ) (l h : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ p i) (unit : ∑ i ∈ s, p i = 1)
    (cap : ∀ i ∈ s, (l+h)*first i - l*h ≤ second i) :
    (l+h)*(∑ i ∈ s, p i*first i)-l*h ≤ ∑ i ∈ s,p i*second i := by
  have z : ∀ i ∈ s, (l+h)*(p i*first i)-p i*(l*h) ≤ p i*second i := by
    intro i hi
    linarith [mul_le_mul_of_nonneg_left (cap i hi) (pos i hi)]
  have m := Finset.sum_le_sum z
  rwa [Finset.sum_sub_distrib, ←Finset.mul_sum,←Finset.sum_mul,unit,one_mul] at m

theorem change_coordinates (l h n x : ℝ) (p : 0 < l) (q : l < h) (a : 0 < x) :
    n^2/x*((h-x)/(h-l)/l+(x-l)/(h-l)/h) =
      (n/l+n/h)*(n/x)-(n/h)*(n/l) := by
  have r := p.trans q
  have s := sub_pos.mpr q
  field_simp
  ring

end LocalPrices
