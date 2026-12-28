module

public import TwoCopies.Sectors

@[expose] public section
noncomputable section
namespace TwoCopies


variable {ι : Type*}

def layer (s : Finset ι) (size : ι → ℕ) (u : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ s, if k < size i then u i else 0

theorem count (a b n : ℕ) (ha : a ≤ n) (x y : ℝ) :
    (∑ k ∈ Finset.range n, (if k < a then x else 0)*(if k < b then y else 0)) =
    min a b * (x*y) := by
  have e (k : ℕ) : (if k < a then x else 0)*(if k < b then y else 0) =
      if k < min a b then x*y else 0 := by
    simp only [lt_min_iff]
    by_cases h : k < a <;> by_cases j : k < b <;> simp [h,j]
  have z : (Finset.range n).filter (fun k => k < min a b) = Finset.range (min a b) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
    omega
  simp_rw [e]
  rw [← Finset.sum_filter, z, Finset.sum_const, Finset.card_range,nsmul_eq_mul]

theorem mass (s : Finset ι) (size : ι → ℕ) (u : ι → ℝ) (n : ℕ)
    (bound : ∀ i ∈ s, size i ≤ n) :
    ∑ k ∈ Finset.range n, layer s size u k = ∑ i ∈ s, size i * u i := by
  unfold layer
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have z : (Finset.range n).filter (fun k => k < size i) = Finset.range (size i) := by
    have := bound i hi
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [← Finset.sum_filter, z, Finset.sum_const, Finset.card_range,nsmul_eq_mul]

theorem weyr (s : Finset ι) (size : ι → ℕ) (u : ι → ℝ) (n : ℕ)
    (bound : ∀ i ∈ s, size i ≤ n) :
    (∑ k ∈ Finset.range n, (layer s size u k)^2) =
      ∑ i ∈ s, ∑ j ∈ s, min (size i) (size j) * (u i * u j) := by
  simp only [layer,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [count _ _ _ (bound j hj), min_comm, mul_comm (u j)]

theorem normalize (j k u v d : ℝ) (a : j ≠ 0) (b : k ≠ 0) :
    (j*u)*(k*v)*(min j k/(j*k))/d = min j k*(u*v)/d := by
  congr 1
  field_simp

theorem telescope (n : ℕ) (x : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, (x (k+1) - x k) = x n-x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

end TwoCopies
