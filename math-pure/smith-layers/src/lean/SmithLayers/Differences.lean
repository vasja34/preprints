module

public import SmithLayers.Bier

@[expose] public section

noncomputable section
namespace SmithLayers.Equal

open Finset

/-- A column block on consecutive levels, with an arbitrary first row. -/
def value (r : ℕ) (x : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ i ∈ range (r+1), (t.choose i : ℤ) * x i

theorem start (x : ℕ → ℤ) (t : ℕ) : value 0 x t = x 0 := by simp [value]

theorem diff (r : ℕ) (x : ℕ → ℤ) (t : ℕ) :
    value (r+1) x (t+1) - value (r+1) x t = value r (fun i => x (i+1)) t := by
  rw [value,value,value,← sum_sub_distrib,sum_range_succ']
  simp [Nat.choose_succ_succ,add_mul]

def put (u : ℤ) (x : ℕ → ℤ) := fun i => if i = 0 then u else x (i-1)

theorem fixed_sequence (r : ℕ) (x : ℕ → ℤ) (t : ℕ) (u : ℤ) :
    value (r+1) (put u x) t = value (r+1) (put 0 x) t + u := by
  unfold value
  conv_lhs => rw [sum_range_succ']
  conv_rhs => lhs; rw [sum_range_succ']
  simp [put]

/-- Dividing the values on a finite window needs no division of a
    coefficient outside that window. The window may be empty. -/
theorem divide_window (r : ℕ) (x : ℕ → ℤ) (a l : ℕ) (m : ℤ)
    (h : ∀ t < l, m ∣ value r x (a+t)) :
    ∃ z : ℕ → ℤ, ∀ t < l, value r x (a+t) = m * value r z (a+t) := by
  induction r generalizing l x with
  | zero =>
    by_cases b : 0 < l
    · obtain ⟨v,e⟩ := h 0 b
      rw [start] at e
      exact ⟨fun _ => v, fun t _ => by rw [start,start,e]⟩
    exact ⟨0, fun _ _ => by omega⟩
  | succ r ih =>
    by_cases b : 0 < l
    · have d (t) (le : t < l-1) : m ∣ value r (fun i => x (i+1)) (a+t) := by
        rw [← diff,add_assoc]
        exact dvd_sub (h _ (by omega)) (h _ (by omega))
      obtain ⟨z,f⟩ := ih _ _ d
      obtain ⟨v,e⟩ := h 0 b
      let w := put (v - value (r+1) (put 0 z) (a+0)) z
      refine ⟨w,?_⟩
      intro t ht
      induction t with
      | zero =>
        unfold w
        rw [e,fixed_sequence,add_sub_cancel]
      | succ t ih =>
        have d1 := diff r x (a+t)
        have d2 := diff r w (a+t)
        have u : (fun i => w (i+1)) = z := by funext i; simp [w,put]
        rw [u] at d2
        have a1 := f t (by omega)
        have a2 := ih (by omega)
        rw [a1] at d1
        rw [← add_assoc]
        linear_combination d1 + a2 - m*d2
    exact ⟨0,fun _ _ => by omega⟩

end SmithLayers.Equal
