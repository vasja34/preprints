module

public import FlagResolution.Conditional

/-! # A repeated cut detects the loss at the positive part -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase.Bit
open Set MeasureTheory Scores

variable {m : ℕ} {a b : Bit m}

theorem repeated (h : a.j ≠ b.j) (z : ℤ) :
    let y := average z a b b
    let p := chance b.a b.x
    p*(y+2*(1-p)) ≤ hinge z a b b := by
  have v : (law m).real (a.event ∩ b.event) = chance a.a a.x * chance b.a b.x := by
    rw [← a.mean,← b.mean,a.probability,b.probability]
    exact two_coords h _ _
  have i : Integrable (fun u => ((z:ℝ)+2) * b.val u) (law m) := b.int.const_mul _
  have g : Integrable ((a.event ∩ b.event).indicator (1 : Space m → ℝ)) (law m) :=
    (integrable_const _).indicator (a.meas.inter b.meas)
  have d : ∀ u, ((z:ℝ)+2)*b.val u +
      (a.event ∩ b.event).indicator (1 : Space m → ℝ) u ≤ max (sum z a b b u) 0 := by
    intro u
    by_cases e : u ∈ b.event
    · apply le_max_of_le_left
      by_cases l : u ∈ a.event <;> simp [sum,val,e,l] <;> linarith
    · simp [val,e]
  have q := integral_mono (i.add g) ((sum_int z a b b).sup (integrable_const _)) d
  simp only [Pi.add_apply,Pi.sup_apply] at q
  rw [integral_add i g,integral_const_mul,b.integral,integral_indicator_one (a.meas.inter b.meas),
      v] at q
  dsimp only [average,hinge]
  apply le_trans _ q
  exact le_of_eq (by ring)

theorem lower_square (h : a.j ≠ b.j) (z : ℤ) (w : |average z a b b| ≤ 2) :
    let y := average z a b b
    let p := chance b.a b.x
    tent y - 2*(p-(2+y)/4)^2 ≤ hinge z a b b - max y 0 := by
  dsimp only
  have l := repeated h z
  dsimp only at l
  rw [tent,max_eq_left (sub_nonneg.mpr w)]
  rcases le_total (average z a b b) 0 with s | s
  · rw [abs_of_nonpos s,max_eq_right s]; linarith
  · rw [abs_of_nonneg s,max_eq_left s]; linarith

end FlagResolution.Phase.Bit
