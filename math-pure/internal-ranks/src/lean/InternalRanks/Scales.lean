module

public import InternalRanks.Columns

@[expose] public section
noncomputable section
namespace InternalRanks


variable {ι : Type*}

theorem one_sided (u v a b c : ℝ)
    (l : 0 ≤ a-u) (h : a-u ≤ c) (r : 0 ≤ b-v) (g : b-v ≤ c) :
    |u-v-(a-b)| ≤ c := by
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sum_tail (x s t T : ℝ)
    (h : x = s-t) (l : |s| ≤ T) (r : |t| ≤ T) : |x| ≤ 2*T := by
  rw [h]
  linarith [abs_sub s t]

theorem row_error (s : Finset ι) (E x : ι → ℝ) (T L : ℝ)
    (cap : ∑ i ∈ s, |E i| ≤ L)
    (pos : 0 ≤ T) (bound : ∀ i ∈ s, |x i| ≤ 2*T) :
    |∑ i ∈ s, E i*x i| ≤ 2*L*T := by
  calc
    _ ≤ ∑ i ∈ s, |E i*x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |E i| *(2*T) := Finset.sum_le_sum fun i hi => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bound i hi) (abs_nonneg _)
    _ = (∑ i ∈ s, |E i|)*(2*T) := by rw [Finset.sum_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right cap pos]

theorem win (penalty a x T L z e : ℝ) (pos : 0 ≤ L) (lo : 8 ≤ penalty) (cap : a ≤ 1)
    (tail : |x| = T) (err : |e| ≤ 2*L*T)
    (eq : z = (penalty-1-a)*L*x+e) : (penalty-4)*L*T ≤ |z| := by
  have h : (penalty-1-a)*L*x = z-e := by linarith
  have b := abs_sub z e
  rw [← h,abs_mul,abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ penalty-1-a) pos),tail] at b
  have n : 0 ≤ T := tail ▸ abs_nonneg x
  linarith [mul_nonneg (sub_nonneg.mpr cap) (mul_nonneg pos n)]

theorem normalize (penalty a x y : ℝ) (p : 8 ≤ penalty) (n : 0 ≤ y)
    (l : 0 ≤ a) (h : 4*((penalty-4)*x) ≤ y*(1+penalty-a)) :
    4*(1-5/(penalty+1))*x ≤ y := by
  apply (mul_le_mul_iff_left₀ (by linarith : 0 < penalty+1)).mp
  have nz : penalty+1 ≠ 0 := by linarith
  field_simp
  linarith [mul_nonneg n l]

theorem coefficients :
    (1/64:ℝ)+1/512 < 1/49 ∧ (1/8:ℝ)+4/(7*(1-1/8)) < 1 := by norm_num

end InternalRanks
