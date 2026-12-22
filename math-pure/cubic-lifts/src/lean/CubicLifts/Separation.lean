module

public import CubicLifts.Secant

/-! A lower bound for every pair of distinct height pairs. -/
@[expose] public section
namespace CubicLifts.Spacing
noncomputable section
variable {p k : ℕ} [Fact p.Prime] {r s : ZMod p} {u v : ℂ}

def pairSum (u v : ℂ) (x : Above k r) (y : Above k s) :=
  point u x.val + point v y.val

theorem within {x x' : Above k r} (h : x ≠ x') (hu : u^2 = 1) :
    chord (p^(k+2)) p ≤ ‖point u x.val-point u x'.val‖ := by
  rw [distance hu]
  apply chord_mono _ (twice_steps _)
  exact steps_kernel (by rw [map_sub,x.property,x'.property,sub_self])
    (sub_ne_zero.mpr fun he => h (Subtype.ext he))

theorem distinct {x x' : Above k r} (h : x ≠ x') (hu : u^2 = 1) :
    point u x.val ≠ point u x'.val := by
  have hn : u ≠ 0 := by intro e; rw [e] at hu; norm_num at hu
  exact fun e => h (Subtype.ext (ZMod.injective_stdAddChar (mul_left_cancel₀ hn e)))

theorem sum_steps (x x' : Above k r) (y y' : Above k s) :
    steps (2*(r-s)) ≤ steps (x.val+x'.val-(y.val+y'.val)) := by
  have h := steps_reduction (x.val+x'.val-(y.val+y'.val))
  rw [map_sub,map_add,map_add,x.property,x'.property,y.property,y'.property,
    ← two_mul,← two_mul,← mul_sub] at h
  exact h

theorem pair_bound (hp : 5 ≤ p) (hne : r-s ≠ s-r) (hu : u^2 = 1) (hv : v^2 = 1)
    {x x' : Above k r} {y y' : Above k s} (hne' : (x,y) ≠ (x',y')) :
    gap k r s ≤ ‖pairSum u v x y-pairSum u v x' y'‖ := by
  obtain ⟨hm,hl,hs⟩ := lengths k hp hne
  unfold gap pairSum
  have aux := mul_le_of_le_one_right hm.le hs
  by_cases hx : x = x'
  · subst x'
    have hy : y ≠ y' := fun e => hne' (Prod.ext rfl e)
    rw [add_sub_add_left_eq_sub]
    exact aux.trans (within hy hv)
  by_cases hy : y = y'
  · subst y'
    rw [add_sub_add_right_eq_sub]
    exact aux.trans (within hx hu)
  have ha := distinct hx hu
  have hb := distinct hy hv
  have hA := unit_ray ha
  have hB := unit_ray hb
  have e := angles hu hv ha hb
  dsimp only at e
  have h := chord_mono (sum_steps x x' y y') (twice_steps _)
  rw [← e] at h
  have he := pow_le_pow_left₀ (chord_pos (steps_pos (show 2*(r-s) ≠ 0 by
    intro hh;apply hne;linear_combination hh)) (by have := twice_steps (2*(r-s)); have := space k hp; omega)).le h 2
  rw [chord_half] at he
  have hg := angle_ge (norm_nonneg _) hl.le hs (balance hA hB) he
  have hw := weighted hA hB hm.le hl.le (within hx hu) (within hy hv) hg
  rw [restore ha,restore hb,sub_add_sub_comm] at hw
  exact hw

end
end CubicLifts.Spacing
