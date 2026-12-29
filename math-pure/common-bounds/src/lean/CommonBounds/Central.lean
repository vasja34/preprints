module

public import CommonBounds.Touch
public import CommonBounds.Global

/-! # The lower diagonal corner fixes the central bilinear square -/

@[expose] public section
noncomputable section
namespace CommonBounds

def SquareCover (B : Sheet) := Shaped B ∧ Covers (BelowDiag squareCeiling) B

def Agrees (B F : Sheet) := ∀ ⦃x y⦄, UnitPt x → UnitPt y → B x y = F x y

variable {B : Sheet} {x y t : ℝ}

theorem SquareCover.above (h : SquareCover B) (i : UnitPt x) (j : UnitPt y) :
    quadraticBound x y ≤ B x y := global_separate.2.2 h.1.bend h.2 i j

theorem SquareCover.reflect (h : SquareCover B) : SquareCover (survivalTransform B) :=
  ⟨h.1.survival,by simpa only [pad_quad] using h.2.survival⟩

theorem global_reflected (i : UnitPt x) (j : UnitPt y) :
    quadraticBound x y = survivalTransform quadraticBound x y := by
  have h : SquareCover quadraticBound := ⟨global_least.1,global_least.2.1⟩
  have r := h.reflect
  apply le_antisymm (r.above i j)
  have u := r.above i.reflect j.reflect
  unfold survivalTransform at *
  rw [sub_sub_cancel,sub_sub_cancel] at u
  linarith only [u]

theorem continuous_contact : Continuous quadraticContact := by
  exact join_cont (u := 1/4) Real.continuous_sqrt (continuous_id'.add continuous_const)
    (by rw [sqrt_quarter]; norm_num)

theorem central_slope_pos : 0 < tileSlope := by
  unfold tileSlope expSlope
  have i : Real.exp (-8*(3/8-1/4)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

theorem lower_value :
    quadraticBound (3/8) (3/8) = quadraticLevel (3/8) := by
  rw [global_centre le_rfl (by norm_num) le_rfl (by norm_num),q_wing.extendD le_rfl (by norm_num)]
  unfold tile
  ring

theorem SquareCover.bottom (h : SquareCover B)
    (e : B (3/8) (3/8) = quadraticBound (3/8) (3/8))
    (i : UnitPt x) (j : UnitPt y) (l : min x y ≤ 3/8) : B x y = quadraticBound x y := by
  rw [quadraticBound,(q_wing.patch q_other).lo i j
    ((min_le_iff.mp l).imp_right (fun z => .inl z))]
  exact q_arm.on_strips continuous_contact.continuousOn q_profile.slope.1.continuousOn
    (fun _ u v => q_profile.pos u (by linarith)) h.1 (quad_gate.meets h.2)
    le_rfl (e.trans lower_value) i j l

theorem core_value (i : 3/8 ≤ y) (j : y < 5/8) :
    affineSheet quadraticLevel quadraticSlope (3/8) y < 3/8 := by
  rw [fan_order i,q_wing.extendD le_rfl (by norm_num),q_wing.extendK le_rfl (by norm_num)]
  linarith only [mul_pos (sub_pos.mpr j) central_slope_pos]

theorem SquareCover.central (h : SquareCover B)
    (e : B (3/8) (3/8) = quadraticBound (3/8) (3/8))
    (l : 3/8 ≤ x) (v : x ≤ 5/8) (i : 3/8 ≤ y) (j : y < 5/8) :
    B x y = quadraticBound x y := by
  have ix : UnitPt x := ⟨by linarith,by linarith⟩
  have iy : UnitPt y := ⟨by linarith,by linarith⟩
  have ia : UnitPt (3/8) := ⟨by norm_num,by norm_num⟩
  let F := affineSheet quadraticLevel quadraticSlope
  have low : ∀ ⦃z⦄, 0 ≤ z → z ≤ 3/8 → min z (F z y) ≤ B z y := by
    intro z lz rz
    have t : UnitPt z := ⟨lz,rz.trans ia.2⟩
    have w := h.above t iy
    rwa [quadraticBound,(q_wing.patch q_other).lo t iy (Or.inl rz),clipMargins,
      min_eq_left (rz.trans i)] at w
  have same : B (3/8) y = F (3/8) y := by
    rw [h.bottom e ia iy (min_le_left _ _),quadraticBound,
      (q_wing.patch q_other).lo ia iy (Or.inl le_rfl),clipMargins,min_eq_left i,
      min_eq_right (core_value i j).le]
  have z := tangent_from_left (h.1.bend.1 iy.1 iy.2) (by norm_num) l ix.2
    low (core_value i j) same ((q_profile.smooth_fan y).2 (by norm_num) (by norm_num)).hasDerivWithinAt
  refine le_antisymm (z.trans_eq ?_) (h.above ix iy)
  unfold F
  rw [global_centre l v i j.le,affineSlope,ite_eq_left i,fan_order i,
    q_wing.extendD le_rfl (by norm_num),q_wing.extendK le_rfl (by norm_num)]
  unfold tile
  norm_num [quadraticRate,piecewiseJoin,tileRate]
  ring

theorem SquareCover.central_closed (h : SquareCover B)
    (e : B (3/8) (3/8) = quadraticBound (3/8) (3/8))
    (l : 3/8 ≤ x) (v : x ≤ 5/8) (i : 3/8 ≤ y) (j : y ≤ 5/8) :
    B x y = quadraticBound x y := by
  rcases j.eq_or_lt with o|o
  · subst y
    have u : UnitPt x := ⟨by linarith,by linarith⟩
    have b : UnitPt (5/8) := by constructor <;> norm_num
    refine le_antisymm ?_ (h.above u b)
    have q := h.1.bend.2 u.1 u.2 (show (0:ℝ) ≤ 3/8 by norm_num)
      (show (3/8:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 5/8 by norm_num) b.2
    unfold Chord at q
    rw [h.central e l v le_rfl (by norm_num),h.central (y := 1/2) e l v (by norm_num) (by norm_num),
      global_centre l v le_rfl (by norm_num),global_centre (y := 1/2) l v (by norm_num) (by norm_num)] at q
    rw [global_centre l v (by norm_num) le_rfl]
    unfold tile at q ⊢
    linarith only [q]
  exact h.central e l v i o

theorem reflect_equality (i : UnitPt x) (j : UnitPt y) :
    survivalTransform B (1-x) (1-y) = quadraticBound (1-x) (1-y) ↔ B x y = quadraticBound x y := by
  rw [global_reflected i.reflect j.reflect]
  unfold survivalTransform
  rw [sub_sub_cancel,sub_sub_cancel,add_left_cancel_iff]

theorem SquareCover.lower_pin (h : SquareCover B)
    (e : B (3/8) (3/8) = quadraticBound (3/8) (3/8)) : Agrees B quadraticBound := by
  have j : UnitPt (5/8) := by constructor <;> norm_num
  have k := (reflect_equality j j).mpr (h.central_closed e (by norm_num) le_rfl (by norm_num) le_rfl)
  rw [show (1:ℝ)-5/8=3/8 by norm_num] at k
  intro x y i u
  by_cases m : min x y ≤ 3/8
  · exact h.bottom e i u m
  by_cases n : min (1-x) (1-y) ≤ 3/8
  · exact (reflect_equality i u).mp (h.reflect.bottom k i.reflect u.reflect n)
  obtain ⟨a,b⟩ := lt_min_iff.mp (lt_of_not_ge m)
  obtain ⟨c,d⟩ := lt_min_iff.mp (lt_of_not_ge n)
  exact h.central_closed e a.le (by linarith) b.le (by linarith)

theorem SquareCover.upper_pin (h : SquareCover B)
    (e : B (5/8) (5/8) = quadraticBound (5/8) (5/8)) : Agrees B quadraticBound := by
  have j : UnitPt (5/8) := by constructor <;> norm_num
  have k := (reflect_equality j j).mpr e
  rw [show (1:ℝ)-5/8=3/8 by norm_num] at k
  exact fun _ _ i u => (reflect_equality i u).mp (h.reflect.lower_pin k i.reflect u.reflect)

end CommonBounds
