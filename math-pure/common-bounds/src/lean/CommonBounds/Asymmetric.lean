module

public import CommonBounds.Symmetric

/-! # Attaining both boundary losses with unequal polynomial changes -/

@[expose] public section
noncomputable section
namespace CommonBounds
namespace Pulse

def bottomChange (t : ℝ) : Pulse := ⟨t,2*tileRate/3,0,0⟩
def width (h : ℝ) := h^3/256
def rise (t : ℝ) := factor*(1/8 + t/2 + 2*t^2/3)
def drop (h t : ℝ) := factor*h*(1+2*t)
def gain (h : ℝ) := 2*factor*h^2
def topChange (h : ℝ) := motion h (rise (width h)) (drop h (width h)) (gain h)

variable {h t : ℝ}

theorem bottom_valid (l : 0 < t) (r : t ≤ 1/8) : (bottomChange t).Valid := by
  have v := tilt_pos
  refine ⟨l,r,?_,le_rfl,le_rfl,?_,?_,?_⟩
  · simp only [bottomChange]; positivity
  · simp only [bottomChange]; linarith
  · simp only [rate,bottomChange,mul_zero,sub_zero,add_zero]; positivity
  intro z a _
  simp only [poly,half,bottomChange,zero_mul,mul_zero,add_zero,sub_zero]
  positivity

theorem narrow (l : 0 < h) (r : h ≤ 1/8) : 0 < width h ∧ width h ≤ 1/8 := by
  unfold width
  have w := pow_le_pow_left₀ l.le r 3
  exact ⟨by positivity,by linarith⟩

theorem motion_data (l : 0 < h) (r : h ≤ 1/8) (u : 0 < t) (v : t ≤ 1/8) :
    MotionData h (rise t) (drop h t) (gain h) := by
  have z := factor_pos
  have j := mul_le_mul_of_nonneg_left v z.le
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le v 2) z.le
  have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le r 2) z.le
  have m := mul_le_mul_of_nonneg_left r z.le
  have b := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ factor*h)
  constructor
  · exact l
  · exact r
  · unfold rise
    linarith only [show 0 < factor*t by positivity,show 0 < factor*t^2 by positivity]
  · unfold rise
    linarith only [j,k,z]
  · unfold drop; positivity
  · unfold gain; positivity
  · unfold drop gain
    linarith only [b,m,s,z]
  · unfold rise drop
    have d : 0 ≤ 2*factor*h*t+16*factor*h*t^2/3 := by positivity
    linear_combination d
  unfold rise drop gain
  have d : 0 ≤ 4*factor*h*t+32*factor*h*t^2/3+4*factor*h^2+16*factor*h^2*t := by positivity
  linear_combination d

theorem unequal_match (l : 0 < h) (r : h ≤ 1/8) :
    (bottomChange (width h)).Match (topChange h) := by
  obtain ⟨u,v⟩ := narrow l r
  refine ⟨bottom_valid u v,(motion_data l r u v).valid,?_,?_,?_⟩ <;>
    simp only [topChange,bottomChange,width,motion,rise,drop,gain,height,tilt,rate,factor] <;> ring

theorem bottom_cost (t y : ℝ) : (bottomChange t).shift (3/8) y =
    2*tileRate*t^3/3+(y-3/8)*tileRate*t^2 := by
  simp only [shift,height,tilt,rate,bottomChange]
  ring

theorem boundary_example (l : 0 < h) (r : h ≤ 1/8) :
    ∃ B, SquareCover B ∧ excess B (3/8) (3/8) ≤ h^9 ∧
      (∀ ⦃y⦄, InCore y → excess B (3/8) y ≤ h^6) ∧ SomeGap B (factor*h^2/256) := by
  have k := unequal_match l r
  obtain ⟨u,v⟩ := narrow l r
  have a : InCore (3/8) := ⟨le_rfl,by norm_num⟩
  refine ⟨_,k.covers,(k.core_cost a a).trans ?_,?_,k.opposite (motion_data l r u v).mid⟩
  · rw [bottom_cost,sub_self,zero_mul,zero_mul,add_zero]
    unfold width
    have d := mul_le_mul_of_nonneg_right tilt_le (by positivity : 0 ≤ h^9)
    have z : 0 ≤ h^9 := by positivity
    nlinarith only [d,z]
  intro y i
  apply (k.core_cost a i).trans
  rw [bottom_cost]
  have b : y-3/8 ≤ 1/4 := by linarith only [i.2]
  have e := mul_le_mul_of_nonneg_right b (mul_nonneg tilt_pos.le (sq_nonneg (width h)))
  have f := mul_le_mul_of_nonneg_left v (mul_nonneg tilt_pos.le (sq_nonneg (width h)))
  have w := mul_le_mul_of_nonneg_right tilt_le (sq_nonneg (width h))
  calc
    _ ≤ (width h)^2 := by nlinarith only [e,f,w,sq_nonneg (width h)]
    _ ≤ h^6 := by unfold width; nlinarith only [show 0 ≤ h^6 by positivity]

end Pulse
end CommonBounds
