import SplitArithmetic.Obstruction
import SplitArithmetic.Witness

/-! Two distinct losses. Determinants miss the evaluation index.
Even unshifted divisibility at every named class need not repair this. -/
namespace SplitArithmetic
namespace Five

def blue : Op := ⟨0,-3,3,0⟩
def plum : Op := ⟨0,-1,9,0⟩
def third : Op := ⟨-9,-2,45,9⟩
def shift : Op := ⟨2,-1,-9,5⟩
def undo : Op := ⟨5,1,9,2⟩

theorem all_strict :
    Strict child q (act blue) ∧ Strict child q (act plum) ∧ Strict child q (act third) ∧
    Strict child q (act shift) ∧ Strict child q (act undo) := by
  simp only [action_test reach frame, permitted]
  decide

theorem three_readings :
    readings blue = readings plum ∧ readings plum = readings third ∧
      ∀ r s, readings plum r s = r^2+9*s^2 := by
  refine ⟨(same_readings _ _).mpr ?_, (same_readings _ _).mpr ?_, ?_⟩
  · unfold trace det; decide
  · unfold trace det; decide
  intro r s
  rw [readings, det_identity, show trace plum = 0 by decide, show det plum = 9 by decide]
  ring

theorem double_move :
    compose blue blue = scalar (-9) ∧ compose plum plum = scalar (-9) ∧
    compose third third = scalar (-9) := by decide

theorem two_grids (x y : ℤ) :
    act blue (x,y) = (-3*y,3*x) ∧ act plum (x,y) = (-y,9*x) ∧
    form blue (x,y) = 3*(x^2+y^2) ∧ form plum (x,y) = 9*x^2+y^2 := by
  simp [act, blue, plum, form, wedge]
  constructor <;> ring

theorem area_third (x y : ℤ) : 2*form third (x,y) = (2*y + 9*x)^2 + 9*x^2 := by
  rw [area_formula]
  simp only [third]
  ring

theorem blue_min {v : Plane} (g : v ≠ 0) : 3 ≤ fee blue v := by
  rcases v with ⟨x,y⟩
  rw [fee, (two_grids x y).2.2.1]
  have h : 1 ≤ x^2+y^2 := by
    by_cases a : x = 0
    · have b : y ≠ 0 := by rintro rfl; exact g (by rw [a]; rfl)
      nlinarith [sq_pos_of_ne_zero b]
    nlinarith [sq_pos_of_ne_zero a, sq_nonneg y]
  exact le_trans (by linarith) (le_abs_self _)

theorem third_min {v : Plane} (g : v ≠ 0) : 2 ≤ fee third v := by
  rcases v with ⟨x,y⟩
  have a := area_third x y
  unfold fee
  apply le_trans _ (le_abs_self _)
  by_cases h : x = 0
  · have b : y ≠ 0 := by rintro rfl; exact g (by rw [h]; rfl)
    rw [h] at a ⊢
    nlinarith [sq_pos_of_ne_zero b]
  nlinarith [sq_pos_of_ne_zero h, sq_nonneg (2*y+9*x)]

theorem incompatible :
    fee blue up = 3 ∧ fee plum up = 1 ∧ fee third up = 2 ∧
    (¬∃ v, reachAll blue v) ∧ reachAll plum up ∧ (¬∃ v, reachAll third v) := by
  refine ⟨by decide,by decide,by decide,?_,(at_unit _).mpr (by decide),?_⟩
  · rintro ⟨v,g⟩
    have h : fee blue v = 1 := (eval_test _ _).mp g
    by_cases a : v = 0
    · rw [a] at h; exact absurd h (by decide)
    have := blue_min a
    omega
  rintro ⟨v,g⟩
  have h : fee third v = 1 := (eval_test _ _).mp g
  by_cases a : v = 0
  · rw [a] at h; exact absurd h (by decide)
  have := third_min a
  omega

theorem triple :
    (∃ z : Plane, act blue up = (3:ℤ) • z) ∧
    ¬∃ z : Plane, act plum up = (3:ℤ) • z := by
  refine ⟨⟨west, by decide⟩,?_⟩
  rintro ⟨z,e⟩
  have g := congrArg Prod.fst e
  simp [act, plum, up] at g
  omega

theorem output_tie (v : Plane) (k : ℤ) :
    (∃ z, act plum v = k • z) ↔ ∃ z, act third v = k • z := by
  constructor
  · rintro ⟨z,g⟩
    refine ⟨act shift z, ?_⟩
    rw [← act_scale, ← g, ← act_compose, show compose shift plum = third by decide]
  rintro ⟨z,g⟩
  refine ⟨act undo z, ?_⟩
  rw [← act_scale, ← g, ← act_compose, show compose undo third = plum by decide]

theorem mark_tie (v : Plane) (k : ℤ) :
    (∃ z, level 3 z ∧ act plum v = k • z) ↔ ∃ z, level 3 z ∧ act third v = k • z := by
  constructor
  · rintro ⟨z,b,g⟩
    refine ⟨act shift z, (act_on_line shift 3).mpr (by unfold permitted; decide) _ b, ?_⟩
    rw [← act_scale, ← g, ← act_compose, show compose shift plum = third by decide]
  rintro ⟨z,b,g⟩
  refine ⟨act undo z, (act_on_line undo 3).mpr (by unfold permitted; decide) _ b, ?_⟩
  rw [← act_scale, ← g, ← act_compose, show compose undo third = plum by decide]

theorem joint_reading :
    shifted 3 third 3 2 ∧ ¬ shifted 3 plum 3 2 := by
  rw [shift_arithmetic, shift_arithmetic]
  decide

end Five

theorem mark_needed :
    let T := chosen 0 1 2
    let U := chosen 0 1 (-2)
    permitted 5 T ∧ permitted 5 U ∧ sameReplies 1 T U ∧
    shifted 5 T (-2) 1 ∧ ¬ shifted 5 U (-2) 1 := by
  dsimp only
  refine ⟨?_, ?_, invariant (tag_sufficient ?_ ?_ ((same_readings _ _).mpr ?_)), ?_, ?_⟩
  all_goals try simp only [shift_arithmetic, sameTag, permitted]
  all_goals decide

end SplitArithmetic
