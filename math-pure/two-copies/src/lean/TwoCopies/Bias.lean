module

public import TwoCopies.Sectors

@[expose] public section
noncomputable section
namespace TwoCopies


variable {ι κ : Type*}

def variance (s : Finset ι) (x : ι → ℝ) (b d : ℝ) := ∑ i ∈ s, (x i - b/d)^2

theorem bias (s : Finset ι) (x : ι → ℝ) (b d : ℝ)
    (size : (s.card : ℝ) = d) (pos : d ≠ 0) (total : ∑ i ∈ s, x i = b) :
    ∑ i ∈ s, x i^2 = b^2/d + variance s x b d := by
  unfold variance
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, size, ← Finset.sum_mul, ← Finset.mul_sum,total]
  field_simp
  ring

theorem var_pos (s : Finset ι) (x : ι → ℝ) (b d : ℝ) : 0 ≤ variance s x b d :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem uniform (s : Finset ι) (x : ι → ℝ) (b d : ℝ)
    (zero : variance s x b d = 0) (i : ι) (hi : i ∈ s) : x i = b/d := by
  have e := Finset.single_le_sum (f := fun j => (x j-b/d)^2)
    (fun j _ => sq_nonneg _) hi
  unfold variance at zero
  nlinarith [sq_nonneg (x i-b/d)]

theorem remove_tail (u p d b b' x x' : ℝ) (pos : u ≠ 0)
    (drop : x-x' = u*p) (m : b-b' = u)
    (h : x = b/d) (t : x' = b'/d) : p = 1/d := by
  apply mul_left_cancel₀ pos
  rw [← drop,h,t,← sub_div,m]
  ring

theorem average (s : Finset ι) (a : Finset κ) (p : κ → ℝ)
    (x : κ → ι → ℝ) (b d : ℝ)
    (size : (s.card : ℝ) = d) (pos : d ≠ 0) (one : ∑ k ∈ a, p k = 1)
    (h : ∀ k ∈ a, ∑ i ∈ s, x k i = b) :
    (∑ k ∈ a, p k * ∑ i ∈ s, (x k i)^2) =
      b^2/d + ∑ k ∈ a, p k * variance s (x k) b d := by
  calc
    _ = ∑ k ∈ a, p k * (b^2/d + variance s (x k) b d) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [bias _ _ _ _ size pos (h k hk)]
    _ = _ := by
      simp_rw [mul_add,Finset.sum_add_distrib, ← Finset.sum_mul,one,one_mul]

theorem profile (s : Finset ι) (c : ι → ℝ) (k d : ℝ)
    (pos : 0 ≤ k) (tot : ∑ i ∈ s, c i ≤ k*d)
    (lo : ∀ i ∈ s, 0 ≤ c i) (hi : ∀ i ∈ s, c i ≤ k) :
    ∑ i ∈ s, (c i)^2 ≤ k^2*d := by
  have h : ∑ i ∈ s, (c i)^2 ≤ ∑ i ∈ s, k * c i :=
    Finset.sum_le_sum fun i hi' => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hi i hi') (lo i hi')
  rw [← Finset.mul_sum] at h
  rw [pow_two,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left tot pos)


theorem pair_cost (s : Finset ι) (c e : ι → ℝ) (k d : ℝ)
    (pos : 0 ≤ k) (tot : ∑ i ∈ s, c i ≤ k*d)
    (lo : ∀ i ∈ s, 0 ≤ c i) (hi : ∀ i ∈ s, c i ≤ k) :
    (∑ i ∈ s, c i*e i)^2 ≤ k^2*d * ∑ i ∈ s, (e i)^2 :=
  (Finset.sum_mul_sq_le_sq_mul_sq s c e).trans
    (mul_le_mul_of_nonneg_right (profile s c k d pos tot lo hi)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem truncated (j l : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range j, if i < l then x else 0) = min j l * x := by
  have z : (Finset.range j).filter (fun i => i < l) = Finset.range (min j l) := by
    ext i
    simp [lt_min_iff]
  rw [← Finset.sum_filter,z,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem cancellation (j u loss k L : ℝ) (p : 0 < j) :
    j*u*(k/L - loss/(j*L)) = j*u*(k/L) - u*loss/L := by
  by_cases h : L = 0
  · simp [h]
  field_simp

end TwoCopies
