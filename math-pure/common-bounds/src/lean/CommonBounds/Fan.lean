module

public import CommonBounds.Slopes

/-! # Extending changing chord slopes to a square -/

@[expose] public section
noncomputable section
namespace CommonBounds

def affineSheet (d k : ℝ → ℝ) (x y : ℝ) :=
  if x ≤ y then d x + (y-x)*k x else d y + (x-y)*k y

def affineSlope (k p : ℝ → ℝ) (y x : ℝ) :=
  if x ≤ y then k x + (y-x)*p x else k y

/-- On the smaller coordinate the tangent slope decreases. -/
structure Profile (r : ℝ) (d k p : ℝ → ℝ) : Prop where
  zero : d 0 = 0
  start : 0 ≤ k 0
  level : Smooth r d (fun t => 2*k t)
  slope : Smooth r k p
  nonneg : ∀ ⦃x⦄, 0 < x → x < r → 0 ≤ p x
  dec : ∀ ⦃x y⦄, 0 < x → x ≤ y → y < r → p y ≤ p x

variable {r x y z t s : ℝ} {d k p : ℝ → ℝ}

theorem fan_order (h : x ≤ y) : affineSheet d k x y = d x + (y-x)*k x :=
  ite_eq_left h

theorem fan_sym (d k : ℝ → ℝ) (x y : ℝ) : affineSheet d k x y = affineSheet d k y x := by
  rcases lt_trichotomy x y with h|h|h
  · rw [fan_order h.le]
    exact (ite_eq_right h.not_ge).symm
  · rw [h]
  · rw [fan_order h.le]
    exact ite_eq_right h.not_ge

theorem Profile.inc (P : Profile r d k p) (x0 : 0 ≤ x) (xy : x ≤ y) (yr : y ≤ r) :
    k x ≤ k y := P.slope.inc P.nonneg x0 xy yr

theorem Profile.pos (P : Profile r d k p) (x0 : 0 ≤ x) (xr : x ≤ r) : 0 ≤ k x :=
  P.start.trans (P.inc le_rfl x0 xr)

theorem Profile.smooth_fan (P : Profile r d k p) (y : ℝ) :
    Smooth r (fun x => affineSheet d k x y) (affineSlope k p y) := by
  let f (x : ℝ) := d x + (y-x)*k x
  let g (x : ℝ) := d y + (x-y)*k y
  have eq : f y = g y := rfl
  have cf : Continuous f :=
    P.level.1.add ((continuous_const.sub continuous_id').mul P.slope.1)
  have cg : Continuous g :=
    continuous_const.add ((continuous_id'.sub continuous_const).mul continuous_const)
  refine ⟨join_cont cf cg eq,?_⟩
  intro x hx hr
  refine join_deriv (p := fun u => k u + (y-u)*p u) (q := fun _ => k y) eq
    (by simp) ?_ ?_
  · intro _
    have t := (P.level.2 hx hr).add (((hasDerivAt_id' x).const_sub y).mul (P.slope.2 hx hr))
    convert t using 1
    ring
  · intro _
    simpa only [one_mul] using
      (((hasDerivAt_id' x).sub_const y).mul_const (k y)).const_add (d y)

theorem Profile.tangent (P : Profile r d k p) (x0 : 0 < x) (xy : x ≤ y) (yr : y < r) :
    k y ≤ k x + (y-x)*p x := by
  rcases eq_or_lt_of_le xy with e|h
  · simp [e]
  obtain ⟨u,m,g⟩ := P.slope.sec x0.le h yr.le
  have w := P.dec x0 m.1.le (m.2.trans yr)
  linarith only [g, mul_le_mul_of_nonneg_left w (sub_nonneg.mpr xy)]

theorem Profile.own (P : Profile r d k p) (z : ℝ) (x0 : 0 < x) (xy : x ≤ y) (yr : y < r) :
    affineSlope k p z y ≤ affineSlope k p z x := by
  unfold affineSlope
  by_cases yz : y ≤ z
  · rw [ite_eq_left yz, ite_eq_left (xy.trans yz)]
    have w := P.dec x0 xy yr
    linarith only [P.tangent x0 xy yr, mul_le_mul_of_nonneg_left w (sub_nonneg.mpr yz)]
  rw [ite_eq_right yz]
  by_cases xz : x ≤ z
  · rw [ite_eq_left xz]
    exact P.tangent x0 xz ((lt_of_not_ge yz).trans yr)
  rw [ite_eq_right xz]

theorem Profile.cross (P : Profile r d k p) (s0 : 0 ≤ s) (st : s ≤ t) (tr : t ≤ r)
    (x0 : 0 < x) (xr : x < r) : affineSlope k p s x ≤ affineSlope k p t x := by
  have hp := P.nonneg x0 xr
  unfold affineSlope
  by_cases xs : x ≤ s
  · rw [ite_eq_left xs,ite_eq_left (xs.trans st)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right st x) hp) _
  rw [ite_eq_right xs]
  by_cases xt : x ≤ t
  · rw [ite_eq_left xt]
    exact (P.inc s0 (le_of_not_ge xs) xr.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr xt) hp))
  rw [ite_eq_right xt]
  exact P.inc s0 st tr

theorem Profile.fan_mass (P : Profile r d k p) : Rect 0 r (affineSheet d k) := by
  intro x y s t x0 xy yr s0 st tr
  have a := P.smooth_fan s
  have b := P.smooth_fan t
  have c : Smooth r (fun u => affineSheet d k u t - affineSheet d k u s)
      (fun u => affineSlope k p t u - affineSlope k p s u) :=
    ⟨b.1.sub a.1, fun _ h j => (b.2 h j).sub (a.2 h j)⟩
  have h := c.inc (fun _ l m => sub_nonneg.mpr (P.cross s0 st tr l m)) x0 xy yr
  unfold Mass
  linarith only [h]

theorem Profile.fan_inc (P : Profile r d k p) (x0 : 0 ≤ x) (xy : x ≤ y)
    (yr : y ≤ r) (t0 : 0 ≤ t) (tr : t ≤ r) : affineSheet d k x t ≤ affineSheet d k y t := by
  apply (P.smooth_fan t).inc _ x0 xy yr
  intro s hs hr
  unfold affineSlope
  split
  · rename_i h
    exact add_nonneg (P.pos hs.le hr.le) (mul_nonneg (sub_nonneg.mpr h) (P.nonneg hs hr))
  · exact P.pos t0 tr

theorem Profile.surface (P : Profile r d k p) : Surface r (affineSheet d k) where
  pos := by
    intro x y x0 xr y0 yr
    refine le_trans ?_ (P.fan_inc le_rfl x0 xr y0 yr)
    rw [fan_order y0,P.zero,sub_zero]
    exact add_nonneg le_rfl (mul_nonneg y0 P.start)
  mono_x := fun _ _ _ h i j l m => P.fan_inc h i j l m
  mono_y := by
    intro x y u x0 xy yr u0 ur
    rw [fan_sym d k u x, fan_sym d k u y]
    exact P.fan_inc x0 xy yr u0 ur
  bend := by
    constructor
    · intro u _ _
      exact (P.smooth_fan u).bend (fun _ _ => P.own u)
    · intro u _ _
      rw [show affineSheet d k u = (fun t => affineSheet d k t u) from funext (fan_sym d k u)]
      exact (P.smooth_fan u).bend (fun _ _ => P.own u)
  rect := P.fan_mass

end CommonBounds
