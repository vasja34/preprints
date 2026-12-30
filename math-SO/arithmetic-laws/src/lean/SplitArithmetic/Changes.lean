import SplitArithmetic.Readings

/-! An allowed change of coordinates acts invertibly on classes. The
two witnesses on pieces are required only to induce inverse actions. -/
namespace SplitArithmetic

structure Change (m : ℤ) (A B : Op) : Prop where
  forward : permitted m A
  backward : permitted m B
  fixes : act A up = up
  after : compose A B = scalar 1
  before : compose B A = scalar 1

def conjugate (m : ℤ) (T U : Op) :=
  ∃ A B, Change m A B ∧ compose A T = compose U A

def shear (s h : ℤ) : Op := ⟨s,0,h,1⟩

variable {T U A B : Op} {m : ℤ}

theorem comp_three (S T U : Op) :
    compose (compose S T) U = compose S (compose T U) := by
  apply op_ext <;> simp only [compose] <;> ring

theorem comp_one (T : Op) : compose T (scalar 1) = T ∧ compose (scalar 1) T = T := by
  simp [scalar, compose]

theorem action_inverse (h : compose A B = scalar 1) (v : Plane) :
    act A (act B v) = v := by
  rw [← act_compose, h, act_scalar, one_smul]

theorem Change.reverse (g : Change m A B) : Change m B A := by
  refine ⟨g.backward, g.forward, ?_, g.before, g.after⟩
  exact (congrArg (act B) g.fixes.symm).trans (action_inverse g.before _)

theorem Change.unimodular (g : Change m A B) : |det A| = 1 := by
  rw [← is_basis]
  exact Function.bijective_iff_has_inverse.mpr ⟨act B,action_inverse g.before,
    action_inverse g.after⟩

theorem matrix_shear {s h : ℤ} (u : s^2 = 1) (d : m ∣ h) :
    Change m (shear s h) (shear s (-(h*s))) := by
  refine ⟨d,dvd_neg.mpr (dvd_mul_of_dvd_left d _), by simp [act,shear,up],?_,?_⟩
  · apply op_ext <;> simp [compose,shear,scalar,← pow_two, u]
  apply op_ext <;> simp [compose,shear,scalar,← pow_two, u]
  linear_combination -h*u

theorem sym_intertwine (g : Change m A B) (e : compose A T = compose U A) :
    compose B U = compose T B := by
  have k := congrArg (fun X => compose (compose B X) B) e
  rw [← comp_three B, g.before, (comp_one T).2, comp_three B, comp_three U,
    g.after, (comp_one U).1] at k
  exact k.symm

theorem related_readings (g : Change m A B) (e : compose A T = compose U A) :
    readings T = readings U := by
  apply (same_readings _ _).mpr
  have k : compose (compose U A) B = U := by rw [comp_three, g.after,(comp_one U).1]
  have a : compose B (compose A T) = T := by rw [← comp_three, g.before,(comp_one T).2]
  have x := congrArg trace a
  rw [trace_exchange, e, k] at x
  have y := congrArg det a
  rw [e, ← comp_three, det_compose, det_compose] at y
  have z := congrArg det g.before
  rw [det_compose] at z
  exact ⟨x.symm, by rw [← y, mul_assoc, mul_comm (det U), ← mul_assoc, z]; simp [det,scalar]⟩

theorem shifted_through (g : Change m A B) (e : compose A T = compose U A)
    {r k : ℤ} (p : shifted m T r k) : shifted m U r k := by
  obtain ⟨v, w, h⟩ := p
  have hu := congrArg (act A) h
  rw [← act_compose, e, act_compose, act_add, act_scale, act_scale, g.fixes] at hu
  exact ⟨act A v,(act_on_line _ _).mpr g.forward v w, hu⟩

theorem invariant (p : conjugate m T U) : sameReplies m T U := by
  obtain ⟨A,B,g,e⟩ := p
  exact ⟨related_readings g e, fun _ _ _ =>
    ⟨shifted_through g e, shifted_through g.reverse (sym_intertwine g e)⟩⟩

theorem fee_agrees (g : Change m A B) (e : compose A T = compose U A) (v : Plane) :
    fee U (act A v) = fee T v := by
  rw [fee, form, ← act_compose, ← e, act_compose, act_surfaces,
      abs_mul, g.unimodular, one_mul]
  rfl

end SplitArithmetic
