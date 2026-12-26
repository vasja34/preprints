module
public import Calibration.Schedule
@[expose] public section
noncomputable section
namespace Calibration

theorem floor_step {a : ℝ} (ha : 1 < a) (i : ℕ) :
    ⌊((i+1:ℕ):ℝ)*a⌋ = ⌊(i:ℝ)*a⌋ + (steps a i:ℤ) := by
  have h := node_next ha i
  unfold node at h
  have h1 := Int.fract_add_floor ((i:ℝ)*a)
  have h2 := Int.fract_add_floor (((i+1:ℕ):ℝ)*a)
  apply Int.cast_injective (α := ℝ)
  push_cast at *
  linarith

theorem cost_exact {a : ℝ} (ha : 1 < a) (i : ℕ) :
    ((walk a i).length:ℤ) = 1+i+⌊(i:ℝ)*a⌋ := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    simp only [walk,List.length_append,List.length_cons,units,List.length_map,List.length_range]
    rw [floor_step ha]
    omega

theorem prefix_error {a e : ℝ} {C : ℝ → ℝ} (ha : 1 < a)
    (i : ℕ) (h : passes C e (walk a i)) :
    ∀ j ≤ i, |defect C (node a j)| ≤ ((j:ℝ)+⌊(j:ℝ)*a⌋)*e := by
  induction i with
  | zero => simp [node,defect]
  | succ i ih =>
    rw [walk] at h
    have hj := ih (fun u hu => h u (List.mem_append_left _ hu))
    intro j hij
    rcases Nat.eq_or_lt_of_le hij with rfl|hlt
    · have hf := h (node a i,a) (by simp)
      dsimp at hf
      have hb := unit_chain (x := node a (i+1)) (k := steps a i) (C := C) (e := e)
        (fun u hu => h u (List.mem_append_right _ (List.mem_cons_of_mem _ hu)))
      rw [node_next ha i] at hb
      rw [floor_step ha]
      push_cast
      rw [abs_le] at hf hb ⊢
      constructor <;> linarith [(abs_le.mp (hj i le_rfl)).1,(abs_le.mp (hj i le_rfl)).2]
    · exact hj _ (Nat.le_of_lt_succ hlt)

theorem local_bound {C : ℝ → ℝ} {x y t B g : ℝ} (m : Monotone C) (hx : x ≤ t) (hy : t ≤ y)
    (l : |defect C x| ≤ B) (r : |defect C y| ≤ B) (w : y-x ≤ g) :
    |defect C t| ≤ g + B := by
  unfold defect at *
  rw [abs_le]
  constructor <;> linarith [m hx,m hy,(abs_le.mp l).1,(abs_le.mp r).2]

theorem scanner {x y z e : ℝ} (hu : |x| ≤ e) (hv : |y| ≤ e) (hw : |z| ≤ e)
    {b : ℝ} (hb : 0 < b) : |(x - 2*y + z)/(2*b^2)| ≤ 2*e/b^2 := by
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*b^2)]
  field_simp
  rw [abs_le] at hu hv hw ⊢
  constructor <;> linarith

end Calibration
