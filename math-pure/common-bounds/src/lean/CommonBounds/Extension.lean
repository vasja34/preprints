module

public import CommonBounds.Pulse

/-! # Two smooth joins and a decreasing perturbed rate -/

@[expose] public section
noncomputable section
namespace CommonBounds
namespace Pulse

variable (p : Pulse) (x : ℝ)

def afterD := p.height + 2*p.tilt*(x-3/8) + p.rate*(x-3/8)^2
def afterK := p.tilt + p.rate*(x-3/8)

def extraD := piecewiseJoin p.start (fun _ => 0) (piecewiseJoin (3/8) p.patchD p.afterD)
def extraK := piecewiseJoin p.start (fun _ => 0) (piecewiseJoin (3/8) p.patchK p.afterK)
def extraR := piecewiseJoin p.start (fun _ => 0) (piecewiseJoin (3/8) p.patchR (fun _ => p.rate))

def level := quadraticLevel x + p.extraD x
def slope := quadraticSlope x + p.extraK x
def speed := quadraticRate x + p.extraR x

theorem after_level : Smooth 1 p.afterD (fun t => 2*p.afterK t) := by
  have f : Continuous (fun x : ℝ => x-3/8) := continuous_id'.sub continuous_const
  refine ⟨(continuous_const.add (f.const_mul _)).add ((f.pow 2).const_mul _),?_⟩
  intro x _ _
  have j := (hasDerivAt_id' x).sub_const (3/8)
  convert ((j.const_mul (2*p.tilt)).const_add p.height).add ((j.pow 2).const_mul p.rate) using 1
  · rfl
  unfold afterK
  ring

theorem after_slope : Smooth 1 p.afterK (fun _ => p.rate) := by
  refine ⟨continuous_const.add ((continuous_id'.sub continuous_const).const_mul _),?_⟩
  intro x _ _
  convert (((hasDerivAt_id' x).sub_const (3/8)).const_mul p.rate).const_add p.tilt using 1
  · rfl
  ring

theorem zero_smooth : Smooth 1 (fun _ => 0) (fun _ => 0) :=
  ⟨continuous_const,fun x _ _ => hasDerivAt_const x 0⟩

theorem zero_twice : Smooth 1 (fun _ => 0) (fun _ => 2*0) := by
  simpa only [mul_zero] using zero_smooth

variable {p x} {y : ℝ}

theorem Valid.ends (g : p.Valid) :
    p.patchD (3/8) = p.afterD (3/8) ∧ p.patchK (3/8) = p.afterK (3/8) ∧
    p.patchR (3/8) = p.rate := by
  unfold patchD patchK patchR
  rw [g.endpoint]
  simp [poly,half,curve,afterD,afterK,rate,height,tilt]
  ring

theorem Valid.extra_level (g : p.Valid) : Smooth 1 p.extraD (fun t => 2*p.extraK t) := by
  refine zero_twice.join_level ((patch_level g).join_level p.after_level g.ends.1 g.ends.2.1) ?_ ?_
  · simp [piecewiseJoin,g.width.le,patchD,scale,poly]
  · simp [piecewiseJoin,g.width.le,patchK,scale,half]

theorem Valid.extra_slope (g : p.Valid) : Smooth 1 p.extraK p.extraR := by
  refine zero_smooth.join ((patch_slope g).join p.after_slope g.ends.2.1 g.ends.2.2) ?_ ?_
  · simp [piecewiseJoin,g.width.le,patchK,scale,half]
  · simp [piecewiseJoin,g.width.le,patchR,scale,curve]

theorem Valid.smooth_level (g : p.Valid) : Smooth 1 p.level (fun t => 2*p.slope t) := by
  refine ⟨q_level.1.add g.extra_level.1,?_⟩
  intro x i j
  simp only [slope, mul_add]
  exact (q_level.2 i j).add (g.extra_level.2 i j)

theorem Valid.smooth_slope (g : p.Valid) : Smooth 1 p.slope p.speed :=
  ⟨q_smooth.1.add g.extra_slope.1,fun _ i j => (q_smooth.2 i j).add (g.extra_slope.2 i j)⟩

theorem rate_smooth : Smooth 1 expRate (fun t => -8*expRate t) := by
  have d (x : ℝ) : HasDerivAt expRate (-8*expRate x) x := by
    convert ((((hasDerivAt_id' x).sub_const (1/4)).const_mul (-8)).exp).const_mul (2/3) using 1
    · rfl
    unfold expRate
    ring
  exact ⟨continuous_iff_continuousAt.mpr fun x => (d x).continuousAt,fun _ _ _ => d _⟩

theorem Valid.middle (g : p.Valid) (l : p.start ≤ x) (r : x ≤ 3/8) :
    p.speed x = expRate x + p.patchR x := by
  have a := g.base.trans l
  have k : quadraticRate x = expRate x := by
    unfold quadraticRate piecewiseJoin
    rw [ite_eq_left r]
    rcases a.eq_or_lt with i|i
    · subst x
      rw [ite_eq_left le_rfl,root_exp_p]
    rw [ite_eq_right i.not_ge]
  unfold speed extraR piecewiseJoin
  rw [k,ite_eq_left r]
  cases l.eq_or_lt with
  | inl e => subst x; simp [patchR,scale,curve]
  | inr e => rw [ite_eq_right e.not_ge]

theorem Valid.dec_middle (g : p.Valid) (l : p.start ≤ x) (d : x ≤ y) (r : y ≤ 3/8) :
    p.speed y ≤ p.speed x := by
  rcases d.eq_or_lt with e|q
  · rw [e]
  have f : Smooth 1 (fun t => expRate t + p.patchR t)
      (fun t => -8*expRate t + p.third (p.scale t)) :=
    ⟨rate_smooth.1.add (patch_rate g).1,fun _ i j => (rate_smooth.2 i j).add ((patch_rate g).2 i j)⟩
  obtain ⟨w,u,k⟩ := f.sec (by linarith [g.base]) q (by linarith)
  have b := g.bounded (p.scale w) (g.unit (l.trans u.1.le) (u.2.le.trans r))
  have v : tileRate ≤ expRate w := exp_decreases (u.2.le.trans r)
  rw [g.middle (l.trans d) r,g.middle l (d.trans r)]
  have t : -8*expRate w + p.third (p.scale w) ≤ 0 := by linarith
  linarith only [k,mul_nonpos_of_nonpos_of_nonneg t (sub_nonneg.mpr d)]

theorem Valid.terminal (g : p.Valid) (a : 3/8 ≤ x) : p.speed x = tileRate + p.rate := by
  rcases a.eq_or_lt with e|e
  · subst x
    rw [g.middle g.width.le le_rfl,g.ends.2.2]
    rfl
  simp only [speed,quadraticRate,piecewiseJoin,ite_eq_right e.not_ge,
    extraR,ite_eq_right (g.width.trans e).not_ge]

theorem Valid.dec (g : p.Valid) (i : 0 < x) (d : x ≤ y) : p.speed y ≤ p.speed x := by
  have mid : ∀ ⦃s t⦄, p.start ≤ s → s ≤ t → p.speed t ≤ p.speed s := by
    intro s t l k
    rcases le_total t (3/8) with j|j
    · exact g.dec_middle l k j
    rw [g.terminal j]
    rcases le_total s (3/8) with f|f
    · rw [← g.terminal (x := 3/8) le_rfl]
      exact g.dec_middle l f le_rfl
    rw [g.terminal f]
  have before : ∀ ⦃s⦄, s ≤ p.start → p.speed s = quadraticRate s := by
    intro s z
    simp [speed,extraR,piecewiseJoin,z]
  rcases le_total p.start x with u|u
  · exact mid u d
  rcases le_total y p.start with c|c
  · rw [before c,before u]
    exact q_decreases i d
  apply (mid le_rfl c).trans
  rw [before le_rfl,before u]
  exact q_decreases i u

theorem Valid.profile (g : p.Valid) : Profile 1 p.level p.slope p.speed where
  zero := by
    have e : 0 ≤ p.start := le_trans (by norm_num) g.base
    simp [level,extraD,piecewiseJoin,e,q_zero]
  start := by
    have e : 0 ≤ p.start := le_trans (by norm_num) g.base
    simp only [slope,extraK,piecewiseJoin,ite_eq_left e,add_zero]
    exact q_profile.start
  level := g.smooth_level
  slope := g.smooth_slope
  nonneg := by
    intro x i j
    have b := g.dec i j.le
    rw [g.terminal (by norm_num)] at b
    exact (add_nonneg tilt_pos.le g.last).trans b
  dec := fun _ _ i j _ => g.dec i j

theorem Valid.at_a (g : p.Valid) :
    p.extraD (3/8) = p.height ∧ p.extraK (3/8) = p.tilt := by
  simp [extraD,extraK,piecewiseJoin,g.width.not_ge,g.ends.1,g.ends.2.1,afterD,afterK]

theorem Valid.after (g : p.Valid) (a : 3/8 ≤ x) :
    p.extraD x = p.afterD x ∧ p.extraK x = p.afterK x := by
  rcases a.eq_or_lt with e|e
  · subst x
    simp [g.at_a.1,g.at_a.2,afterD,afterK]
  simp [extraD,extraK,piecewiseJoin,(g.width.trans e).not_ge,e.not_ge]

theorem Valid.active (_g : p.Valid) (l : p.start ≤ x) (a : x ≤ 3/8) :
    p.extraD x = p.patchD x ∧ p.extraK x = p.patchK x := by
  rcases l.eq_or_lt with e|e
  · subst x
    simp [extraD,extraK,piecewiseJoin,patchD,patchK,scale,poly,half]
  simp [extraD,extraK,piecewiseJoin,e.not_ge,a]

theorem before (l : x ≤ p.start) : p.extraD x = 0 ∧ p.extraK x = 0 := by
  simp [extraD,extraK,piecewiseJoin,l]

theorem Valid.positive (g : p.Valid) (l : p.start < x) (a : x ≤ 3/8) : 0 < p.extraD x := by
  rw [(g.active l.le a).1]
  have u := sub_nonneg.mpr (g.unit l.le a).2
  have z : 0 < p.scale x := div_pos (sub_pos.mpr l) g.pos
  unfold patchD poly
  exact mul_pos (pow_pos g.pos _) (mul_pos (pow_pos z _) (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg g.a (mul_nonneg g.b u)) (mul_nonneg g.c (sq_nonneg _))))

theorem Valid.at_contact (g : p.Valid) (l : p.start ≤ x) (a : x ≤ 3/8) :
    0 ≤ p.extraD x + p.extraK x/4 := by
  rw [(g.active l a).1,(g.active l a).2]
  have z := g.unit l a
  unfold patchD patchK
  have t := mul_nonneg (sq_nonneg p.h) (g.gate z.1 z.2)
  linear_combination t/8

end Pulse
end CommonBounds
