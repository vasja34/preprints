module

public import CommonBounds.Departure

/-! # A family leaving any prescribed shorter pair of strips fixed -/

@[expose] public section
noncomputable section
namespace CommonBounds
namespace Pulse

def motion (h a d f : ℝ) : Pulse := ⟨h,a,3*a+d,6*a+3*d+f⟩
def equalEnds (h : ℝ) := motion h factor 0 0

variable {h a d f : ℝ}

structure MotionData (h a d f : ℝ) : Prop where
  pos : 0 < h
  small : h ≤ 1/8
  first : factor/8 ≤ a
  upper : a ≤ factor
  i : 0 ≤ d
  j : 0 ≤ f
  total : d+f ≤ factor/2
  atEnd : 0 ≤ 8*h*a-d
  nearEnd : 0 ≤ 16*h*a+8*h*d-2*d-2*f

theorem MotionData.valid (k : MotionData h a d f) : (motion h a d f).Valid := by
  have i := k.i
  have j := k.j
  have v : 0 < a := by linarith [factor_pos,k.first]
  refine ⟨k.pos,k.small,v,?_,?_,?_,?_,?_⟩
  · change 0 ≤ 3*a+d
    positivity
  · change 0 ≤ 6*a+3*d+f
    positivity
  · simp only [motion]
    have z : tileRate = 256*factor := by unfold factor; ring
    linarith only [z,k.upper,k.total,k.i,k.j,factor_pos]
  · simp only [motion,rate]
    have e : 3*a-3*(3*a+d)+(6*a+3*d+f) = f := by ring
    rw [e]
    exact mul_nonneg k.pos.le k.j
  intro z l r
  have u : 0 ≤ 5*(6*a+3*d+f)-8*h*(3*a+d) := by
    linarith only [v,i,j,mul_le_mul_of_nonneg_right k.small (by positivity : 0 ≤ 3*a+d)]
  have s := sub_nonneg.mpr r
  have w := mul_nonneg (sq_nonneg z) (add_nonneg (add_nonneg k.atEnd (mul_nonneg s k.nearEnd))
    (mul_nonneg (sq_nonneg (1-z)) (add_nonneg u
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) k.pos.le)
        (by positivity : 0 ≤ 6*a+3*d+f)) l))))
  simp only [poly,half,motion]
  linear_combination w

theorem MotionData.mid (k : MotionData h a d f) : factor/32 ≤ (motion h a d f).half (1/2) := by
  simp only [half,motion]
  linarith only [k.i,k.j,k.first,factor_pos]

theorem equal_data (l : 0 < h) (u : h ≤ 1/8) : MotionData h factor 0 0 := by
  have v := factor_pos
  refine ⟨l,u,by linarith,le_rfl,le_rfl,le_rfl,by linarith,?_,?_⟩
  · rw [sub_zero]; positivity
  simp only [mul_zero,add_zero,sub_zero]
  positivity

theorem equal_match (l : 0 < h) (u : h ≤ 1/8) : (equalEnds h).Match (equalEnds h) := by
  have g := (equal_data l u).valid
  exact ⟨g,g,rfl,by simp only [tilt,rate,equalEnds,motion]; ring,rfl⟩

theorem equal_shift (h x y : ℝ) : (equalEnds h).shift x y = factor*h^3 := by
  simp only [shift,height,tilt,rate,equalEnds,motion]
  ring

theorem equal_cost (l : 0 < h) (u : h ≤ 1/8) {x y : ℝ} (i : InCore x) (j : InCore y) :
    excess ((equalEnds h).law (equalEnds h)) x y ≤ factor*h^3 :=
  ((equal_match l u).core_cost i j).trans_eq (equal_shift _ _ _)

theorem inside_example (l : 0 < h) (u : h ≤ 1/8) :
    ∃ B, SquareCover B ∧ (∀ ⦃x y⦄, InCore x → InCore y → excess B x y ≤ factor*h^3) ∧
      SomeGap B (factor*h^2/256) := by
  have k := equal_match l u
  exact ⟨_,k.covers,fun _ _ i j => equal_cost l u i j,k.witness (equal_data l u).mid⟩

end Pulse
end CommonBounds
