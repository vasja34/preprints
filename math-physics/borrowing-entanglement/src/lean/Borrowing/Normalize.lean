module

public import Borrowing.MatchLoop

@[expose] public section

/-! Normalization of the actual inputs to the sorting loop. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n : ℕ} {u v : Fin n → ℝ}

theorem length_delta (u v : Fin n → ℝ) :
    |lengthOf u - lengthOf v| ≤ lengthOf (fun i => u i - v i) := by
  have h := length_add (fun i => u i - v i) v
  simp only [sub_add_cancel] at h
  have g := length_sub u (fun i => u i - v i)
  simp only [sub_sub_cancel] at g
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem length_unit (w : Catalyst n) : lengthOf w = 1 := by
  rw [lengthOf,w.unit,sqrt_one]

theorem normalization_stable (w z : Catalyst n)
    (hw : ∀ i, u i = lengthOf u * w i) (hz : ∀ i, v i = lengthOf v * z i) :
    lengthOf u * lengthOf (fun i => w i-z i) ≤ 2*lengthOf (fun i => u i-v i) := by
  have he : (fun i => lengthOf u * (w i-z i)) =
      fun i => (u i-v i)+(lengthOf v-lengthOf u)*z i := by
    funext i
    rw [hw i,hz i]
    ring
  have h := length_add (fun i => u i-v i) (fun i => (lengthOf v-lengthOf u)*z i)
  rw [← he,length_scale,abs_of_nonneg (length_nonneg _),length_scale,length_unit,mul_one,
    abs_sub_comm (lengthOf v)] at h
  linarith only [h,length_delta u v]

def normalizeList (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) (h : 0 < lengthOf u) : Catalyst n :=
  ⟨fun i => u i / lengthOf u,fun i => div_nonneg (hu i) h.le,by
    simp only [div_pow]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← length_sq,mul_inv_cancel₀ (by positivity)]⟩

theorem normalized_entry (hu : ∀ i, 0 ≤ u i) (h : 0 < lengthOf u) (i) :
    u i = lengthOf u * normalizeList u hu h i :=
  (mul_div_cancel₀ _ h.ne').symm

def sineInput (n : ℕ) (i : Fin n) :=
  sin (π*(log ((i.val:ℝ)+1)+2)/(log n+2)) / √((i.val:ℝ)+1)

theorem sine_input (n : ℕ) : sineInput n = fun i => frequency n * raw n i := by
  funext i
  have ha := freq_pos n
  unfold sineInput raw sample wave
  rw [show π*(log ((i.val:ℝ)+1)+2)/(log n+2) =
    frequency n*(log ((i.val:ℝ)+1)+2) by unfold frequency; ring]
  field_simp

theorem sine_length (n : ℕ) : lengthOf (sineInput n) = frequency n * √(energy n) := by
  rw [sine_input,length_scale,abs_of_pos (freq_pos _)]
  rfl

theorem sine_input_pos (hn : 2 ≤ n) : 0 < lengthOf (sineInput n) := by
  rw [sine_length]
  exact mul_pos (freq_pos _) (sqrt_pos.mpr (energy_pos hn))

theorem sine_input_nonneg (n : ℕ) (i : Fin n) : 0 ≤ sineInput n i := by
  rw [sine_input]
  exact mul_nonneg (freq_pos _).le (raw_nonneg _)

theorem generated_sine [NeZero n] (hn : 2 ≤ n) :
    normalizeList (sineInput n) (sine_input_nonneg n) (sine_input_pos hn) = sine n := by
  apply Subtype.ext
  funext i
  change sineInput n i / lengthOf (sineInput n) = sine n i
  rw [sine_length,sine_input,sine_value hn]
  exact mul_div_mul_left _ _ (freq_pos _).ne'

theorem sine_accumulation (n : ℕ) :
    accumulate (sineInput n) (sineInput n) (· * ·) n = lengthOf (sineInput n)^2 := by
  rw [accumulator_full,length_sq]
  simp only [sq]

end Borrowing
