module

public import LocalPrices.Flag

@[expose] public section
noncomputable section
namespace LocalPrices

variable {ι : Type*}

def energy (s : Finset ι) (x : ι → ℝ) := ∑ i ∈ s, x i ^ 2

/-- After the incidence test is summed along the actual layers, the proposed
heights have at least the energy of the nearest flag. The slack controls
the entire squared difference. -/
theorem slack (s : Finset ι) (x y : ι → ℝ)
    (layers : energy s x ≤ ∑ i ∈ s, x i*y i) :
    energy s (fun i => y i - x i) ≤ energy s y - energy s x := by
  unfold energy at *
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_assoc,←Finset.mul_sum] 
  have t : ∑ i ∈ s, y i * x i = ∑ i ∈ s, x i * y i :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  linarith

theorem minimal (s : Finset ι) (x y : ι → ℝ)
    (layers : energy s x ≤ ∑ i ∈ s, x i*y i) :
    energy s x ≤ energy s y := by
  have h := slack s x y layers
  have z : 0 ≤ energy s (fun i => y i-x i) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem unique_heights (s : Finset ι) (x y : ι → ℝ)
    (layers : energy s x ≤ ∑ i ∈ s, x i*y i) (same : energy s y = energy s x)
    (j : ι) (hj : j ∈ s) : x j = y j := by
  have h := slack s x y layers
  have z : (y j - x j)^2 ≤ energy s (fun i => y i-x i) :=
    Finset.single_le_sum (f:=fun i => (y i-x i)^2) (fun _ _ => sq_nonneg _) hj
  nlinarith [sq_nonneg (y j - x j)]

/-- A comparison functional with given one-sided pairings gives a lower bound. -/
theorem supporting (a z c r : ℝ) (pos : 0 < z) (p : 0 ≤ a) (best : a ≤ c)
    (cs : c^2 ≤ z*r) : a^2/z ≤ r := by
  rw [div_le_iff₀ pos,mul_comm r]
  exact (pow_le_pow_left₀ p best 2).trans cs

theorem node (x y d h g k : ℝ) (pos : 0 < k)
    (left : k*x ≤ k-h) (right : k*y ≤ g) (delta : d=h-g) :
    x+y ≤ 1-d/k := by
  rw [le_sub_comm,div_le_iff₀ pos]
  linarith

/-- Two times the area taken away from the initial chord. -/
theorem insert_knot (x y a b : ℝ) :
    x*(1+(1-a*x)) -
    (y*(1+(1-b*y))+(x-y)*((1-b*y)+(1-a*x))) =
    (b-a)*x*y := by ring

theorem forced_slope (u e r s v : ℝ)
    (end1 : r*s-u = 0) (end2 : (r+1)*s-u = e) (average : v = s) :
    u=r*e ∧ v=e := by
  have h : s=e := by linarith
  rw [h] at end1 average
  exact ⟨by linarith,average⟩

theorem flat_floor (s : Finset ι) (y : ι → ℝ) (d : ℝ)
    (sum : ∑ i ∈ s, y i = d) : d^2 ≤ (s.card : ℝ)*energy s y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) y
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sum] at h
  exact h

theorem closeness (a root pairing distance : ℝ) (pos : 0 < root)
    (pair : a ≤ root*pairing) (cosine : distance^2 = 2*(1-pairing)) :
    distance^2 ≤ 2*(1-a/root) := by
  have c : a/root ≤ pairing := (div_le_iff₀ pos).mpr (by linarith)
  linarith

theorem unique_mark (root pairing distance : ℝ) (pos : 0 < root)
    (pair : root ≤ root*pairing) (cosine : distance^2 = 2*(1-pairing)) :
    distance = 0 := by
  have h := closeness root root pairing distance pos pair cosine
  rw [div_self pos.ne'] at h
  nlinarith [sq_nonneg distance]


end LocalPrices
