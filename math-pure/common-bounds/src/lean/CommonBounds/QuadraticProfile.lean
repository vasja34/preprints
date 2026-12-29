module

public import CommonBounds.Parabola

/-! # The three expressions for the quadratic profile -/

@[expose] public section
noncomputable section
namespace CommonBounds

def rootSlope (t : ℝ) := √t - t/3
def rootLevel (t : ℝ) := (4*t*√t-t^2)/3
def rootRate (t : ℝ) := 1/(2*√t)-1/3

def expSlope (t : ℝ) := 1/2 - Real.exp (-8*(t-1/4))/12
def expLevel (t : ℝ) := t - expSlope t/4
def expRate (t : ℝ) := (2/3)*Real.exp (-8*(t-1/4))

def tileSlope := expSlope (3/8)
def tileRate := expRate (3/8)
def lineSlope (t : ℝ) := tileSlope + tileRate*(t-3/8)
def lineLevel (t : ℝ) := 3/8 - (5/8-3/8)*tileSlope + 2*tileSlope*(t-3/8) + tileRate*(t-3/8)^2

def quadraticSlope := piecewiseJoin (3/8) (piecewiseJoin (1/4) rootSlope expSlope) lineSlope
def quadraticLevel := piecewiseJoin (3/8) (piecewiseJoin (1/4) rootLevel expLevel) lineLevel
def quadraticRate := piecewiseJoin (3/8) (piecewiseJoin (1/4) rootRate expRate) (fun _ => tileRate)

variable {x y z r : ℝ} {f g p q : ℝ → ℝ}

theorem Smooth.join (h : Smooth r f p) (i : Smooth r g q) (v : f z = g z)
    (s : p z = q z) : Smooth r (piecewiseJoin z f g) (piecewiseJoin z p q) :=
  ⟨join_cont h.1 i.1 v,fun _ l t => join_deriv v s (fun _ => h.2 l t) (fun _ => i.2 l t)⟩

theorem Smooth.join_level (h : Smooth r f (fun x => 2*p x))
    (i : Smooth r g (fun x => 2*q x)) (v : f z = g z)
    (s : p z = q z) : Smooth r (piecewiseJoin z f g) (fun x => 2*piecewiseJoin z p q x) := by
  have t := h.join i v (congrArg (2*·) s)
  rw [show piecewiseJoin z (fun x => 2*p x) (fun x => 2*q x) =
    (fun x => 2*piecewiseJoin z p q x) by funext x; unfold piecewiseJoin; split <;> rfl] at t
  exact t

theorem root_smooth : Smooth 1 rootSlope rootRate := by
  refine ⟨Real.continuous_sqrt.sub (continuous_id'.div_const 3),?_⟩
  intro x h _
  exact (Real.hasDerivAt_sqrt h.ne').sub ((hasDerivAt_id' x).div_const 3)

theorem root_level : Smooth 1 rootLevel (fun t => 2*rootSlope t) := by
  refine ⟨(((continuous_id'.const_mul 4).mul Real.continuous_sqrt).sub
    (continuous_id'.pow 2)).div_const 3,?_⟩
  intro x h _
  have v := hasDerivAt_id' x
  have u := (((v.const_mul 4).mul (Real.hasDerivAt_sqrt h.ne')).sub (v.pow 2)).div_const 3
  convert u using 1
  · rfl
  unfold rootSlope
  have i := Real.sqrt_pos.mpr h
  field_simp
  norm_num
  linarith only [Real.sq_sqrt h.le]

theorem exp_smooth : Smooth 1 expSlope expRate := by
  have h : Continuous (fun x : ℝ => Real.exp (-8*(x-1/4))) :=
    Real.continuous_exp.comp ((continuous_id'.sub continuous_const).const_mul (-8))
  refine ⟨continuous_const.sub (h.div_const 12),?_⟩
  intro x _ _
  convert (((((hasDerivAt_id' x).sub_const (1/4)).const_mul (-8)).exp).div_const 12).const_sub
    (1/2) using 1
  · rfl
  unfold expRate
  ring

theorem exp_level : Smooth 1 expLevel (fun t => 2*expSlope t) := by
  refine ⟨continuous_id'.sub (exp_smooth.1.div_const 4),?_⟩
  intro x h l
  convert (hasDerivAt_id' x).sub ((exp_smooth.2 h l).div_const 4) using 1
  · rfl
  unfold expRate expSlope
  ring

theorem line_smooth : Smooth 1 lineSlope (fun _ => tileRate) := by
  refine ⟨continuous_const.add ((continuous_id'.sub continuous_const).const_mul _),?_⟩
  intro x _ _
  convert (((hasDerivAt_id' x).sub_const (3/8)).const_mul tileRate).const_add tileSlope using 1
  · rfl
  ring

theorem line_level : Smooth 1 lineLevel (fun t => 2*lineSlope t) := by
  have a : Continuous (fun t : ℝ => t-3/8) := continuous_id'.sub continuous_const
  refine ⟨(continuous_const.add (a.const_mul _)).add ((a.pow 2).const_mul _),?_⟩
  intro x _ _
  have u := (hasDerivAt_id' x).sub_const (3/8)
  convert ((u.const_mul (2*tileSlope)).const_add (3/8-(5/8-3/8)*tileSlope)).add
    ((u.pow 2).const_mul tileRate) using 1
  · rfl
  unfold lineSlope
  ring

theorem sqrt_quarter : √((1:ℝ)/4) = 1/2 :=
  (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

theorem root_exp_k : rootSlope (1/4) = expSlope (1/4) := by
  unfold rootSlope
  rw [sqrt_quarter]
  norm_num [expSlope,sqrt_quarter]

theorem root_exp_d : rootLevel (1/4) = expLevel (1/4) := by
  unfold rootLevel
  rw [sqrt_quarter]
  norm_num [expLevel,expSlope,sqrt_quarter]

theorem root_exp_p : rootRate (1/4) = expRate (1/4) := by
  unfold rootRate
  rw [sqrt_quarter]
  norm_num [expRate,sqrt_quarter]

theorem exp_line_k : piecewiseJoin (1/4) rootSlope expSlope (3/8) = lineSlope (3/8) := by
  norm_num [piecewiseJoin,lineSlope,tileSlope]

theorem exp_line_p : piecewiseJoin (1/4) rootRate expRate (3/8) = tileRate := by
  norm_num [piecewiseJoin,tileRate]

theorem exp_line_d : piecewiseJoin (1/4) rootLevel expLevel (3/8) = lineLevel (3/8) := by
  norm_num [piecewiseJoin,expLevel,lineLevel,tileSlope]
  ring

theorem q_smooth : Smooth 1 quadraticSlope quadraticRate :=
  (root_smooth.join exp_smooth root_exp_k root_exp_p).join line_smooth exp_line_k exp_line_p

theorem q_level : Smooth 1 quadraticLevel (fun t => 2*quadraticSlope t) :=
  (root_level.join_level exp_level root_exp_d root_exp_k).join_level line_level exp_line_d exp_line_k

theorem exp_decreases (xy : x ≤ y) : expRate y ≤ expRate x := by
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num : (0:ℝ) ≤ 2/3)
  linarith

theorem root_decreases (hx : 0 < x) (xy : x ≤ y) : rootRate y ≤ rootRate x := by
  apply sub_le_sub_right
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hx))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt xy) (by norm_num))

theorem q_decreases (hx : 0 < x) (xy : x ≤ y) : quadraticRate y ≤ quadraticRate x := by
  have h : piecewiseJoin (1/4) rootRate expRate y ≤ piecewiseJoin (1/4) rootRate expRate x := by
    unfold piecewiseJoin
    split
    · rename_i hy
      rw [ite_eq_left (xy.trans hy)]
      exact root_decreases hx xy
    rename_i hy
    split
    · rename_i e
      exact (exp_decreases (le_of_not_ge hy)).trans (root_exp_p ▸ root_decreases hx e)
    exact exp_decreases xy
  unfold quadraticRate
  by_cases s : y ≤ 3/8
  · rw [show piecewiseJoin (3/8) (piecewiseJoin (1/4) rootRate expRate) (fun _ => tileRate) y =
      piecewiseJoin (1/4) rootRate expRate y from ite_eq_left s,
      show piecewiseJoin (3/8) (piecewiseJoin (1/4) rootRate expRate) (fun _ => tileRate) x =
      piecewiseJoin (1/4) rootRate expRate x from ite_eq_left (xy.trans s)]
    exact h
  rw [show piecewiseJoin (3/8) (piecewiseJoin (1/4) rootRate expRate) (fun _ => tileRate) y = tileRate from ite_eq_right s]
  unfold piecewiseJoin
  split
  · rename_i e
    split
    · rename_i i
      exact (exp_decreases (by norm_num : (1:ℝ)/4 ≤ 3/8)).trans
        (root_exp_p ▸ root_decreases hx i)
    exact exp_decreases e
  exact le_rfl

theorem q_zero : quadraticLevel 0 = 0 := by norm_num [quadraticLevel,piecewiseJoin,rootLevel]
theorem tilt_pos : 0 < tileRate := mul_pos (by norm_num : (0:ℝ) < 2/3) (Real.exp_pos _)

theorem q_profile : Profile 1 quadraticLevel quadraticSlope quadraticRate where
  zero := q_zero
  start := by norm_num [quadraticSlope,piecewiseJoin,rootSlope]
  level := q_level
  slope := q_smooth
  nonneg := by
    intro t t0 t1
    have u := q_decreases t0 t1.le
    rw [show quadraticRate 1 = tileRate from ite_eq_right (by norm_num : ¬(1:ℝ) ≤ 3/8)] at u
    exact tilt_pos.le.trans u
  dec := fun _ _ l i _ => q_decreases l i

theorem root_identity (x0 : 0 ≤ x) : rootLevel x + (√x-x)*rootSlope x = x := by
  unfold rootLevel rootSlope
  linarith only [Real.sq_sqrt x0]

theorem q_arm : Arm (3/8) quadraticContact quadraticLevel quadraticSlope where
  stop := by norm_num
  init := q_zero
  positive := fun _ l r => reach_start l r
  bound := fun _ _ i => (reach_top i).trans (by norm_num)
  level := by
    intro t t0 ta
    unfold quadraticContact quadraticLevel quadraticSlope piecewiseJoin
    rw [ite_eq_left ta,ite_eq_left ta]
    by_cases e : t ≤ 1/4
    · simp only [e,↓reduceIte]
      exact root_identity t0
    simp only [e,↓reduceIte,expLevel]
    ring
  smooth := ⟨q_level.1, fun _ l h => q_level.2 l (h.trans (by norm_num))⟩

theorem q_wing : Wing (3/8) (5/8) tileSlope tileRate quadraticContact quadraticLevel quadraticSlope quadraticRate where
  start := by norm_num
  width := by norm_num
  stop := by norm_num
  k0 := by
    have h := q_profile.pos (by norm_num : (0:ℝ) ≤ 3/8) (by norm_num)
    norm_num [quadraticSlope,piecewiseJoin] at h
    exact h
  c0 := tilt_pos.le
  matchSlope := by unfold tileRate expRate tileSlope expSlope; ring
  along := q_arm
  up := fun _ l r => reach_up l r
  across := fun _ _ r => reach_top r
  shape := q_profile
  extendK := by
    intro t i _
    change quadraticSlope t = lineSlope t
    rcases i.eq_or_lt with e|l
    · subst t
      exact (ite_eq_left le_rfl).trans exp_line_k
    exact ite_eq_right l.not_ge
  extendD := by
    intro t i _
    change quadraticLevel t = lineLevel t
    rcases i.eq_or_lt with e|l
    · subst t
      exact (ite_eq_left le_rfl).trans exp_line_d
    exact ite_eq_right l.not_ge

end CommonBounds
