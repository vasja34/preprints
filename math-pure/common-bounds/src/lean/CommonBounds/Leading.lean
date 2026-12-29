module

public import CommonBounds.Forward

/-! # Extracting a sharp coefficient from comparisons with perturbed coefficients -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def FromBelow (f : ℝ → ℝ) (v : ℝ) :=
  ∃ g, Tendsto g (𝓝[>] 0) (𝓝 v) ∧ ∀ᶠ t in 𝓝[>] 0, g t ≤ f t

def FromAbove (f : ℝ → ℝ) (v : ℝ) :=
  ∃ g, Tendsto g (𝓝[>] 0) (𝓝 v) ∧ ∀ᶠ t in 𝓝[>] 0, f t ≤ g t

theorem between_coefficients {f : ℝ → ℝ} {b z : ℝ} (p : 0 < b)
    (l : ∀ u, 0 < u → u < b → FromBelow f (u*z))
    (r : ∀ u, b < u → FromAbove f (u*z)) : Tendsto f (𝓝[>] 0) (𝓝 (b*z)) := by
  have c : Continuous (fun u : ℝ => u*z) := continuous_id'.mul continuous_const
  apply tendsto_order.mpr
  constructor
  · intro v i
    have y : Tendsto (fun u => u*z) (𝓝[<] b) (𝓝 (b*z)) :=
      c.continuousAt.continuousWithinAt
    obtain ⟨u,⟨a,d⟩,e⟩ := ((eventually_mem_set.mpr
      (Ioo_mem_nhdsLT p)).and (y.eventually_const_lt i)).exists
    obtain ⟨g,t,h⟩ := l u a d
    exact ((t.eventually_const_lt e).and h).mono fun _ m => m.1.trans_le m.2
  intro v i
  have y : Tendsto (fun u => u*z) (𝓝[>] b) (𝓝 (b*z)) :=
    c.continuousAt.continuousWithinAt
  obtain ⟨u,a,e⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin :
    Ioi b ∈ 𝓝[>] b)).and (y.eventually_lt_const i)).exists
  obtain ⟨g,t,h⟩ := r u a
  exact ((t.eventually_lt_const e).and h).mono fun _ m => m.2.trans_lt m.1

variable {q : ℝ → ℝ} {a b r R x y t u n c : ℝ}

theorem low_scaled (g : 0 < r) (i : 0 < x) (j : x ≤ y) (v : 0 < t) (a b : ℝ) :
    lowSheet a r b (t*x) (t*y) =
    t*(gammaSlope a*(x+y))+t^(1+r)*(b*lowRay r x y) := by
  rw [low_formula g (mul_pos v i) (mul_le_mul_of_nonneg_left j v.le),lowRay,lowRay,
    Real.mul_rpow v.le i.le, Real.rpow_add v,Real.rpow_one]
  ring

theorem Slope.open_side (s : Slope q a) (z : a*y < x) : gammaSlope a*(x+y) < x := by
  have k : 0 < 1+a := by linarith [s.pos]
  unfold gammaSlope
  field_simp
  linarith only [z]

theorem low_taken (s : Slope q a) (g : 0 < r) (i : 0 < x) (j : x ≤ y) (z : a*y < x)
    (b : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, lowSheet a r b (t*x) (t*y) ≤ t*x := by
  have l := ((rpow_zero_limit g).mul_const (b*lowRay r x y)).const_add (gammaSlope a*(x+y))
  rw [zero_mul,add_zero] at l
  filter_upwards [self_mem_nhdsWithin,l.eventually_le_const (s.open_side z)] with t p d
  have v : 0 < t := p
  rw [low_scaled g i j v,Real.rpow_add v,Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_left d v.le]

theorem low_angular_lower (f : PowerData q a n c) (g : 0 < r) (l : r < 1)
    (i : 0 < x) (j : x ≤ y) (z : a*y < x) (w : 0 < b)
    (hits : ∀ᶠ t in 𝓝[>] 0, lowSheet a r b (inputDiagonal q t) t ≤ inputDiagonal q t) :
    FromBelow (fun t : ℝ => rayExcess q a x y t/t^(1+r)) (b*lowRay r x y) := by
  obtain ⟨T,d,u⟩ := forward_floor f g l w.le hits
  refine ⟨_,tendsto_const_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin,(zoom i).eventually (Ioc_mem_nhdsGT d),
    (zoom (i.trans_le j)).eventually (Ioc_mem_nhdsGT zero_lt_one),
    low_taken f.slope g i j z b] with t p v e h
  have st : 0 < t := p
  have out := u v.1 v.2 (mul_le_mul_of_nonneg_left j st.le) e.2
  rw [min_eq_right h,low_scaled g i j st] at out
  apply (le_div_iff₀ (Real.rpow_pos_of_pos st _)).mpr
  unfold rayExcess
  linarith only [out]

theorem low_angular_upper (f : PowerData q a n c) (g : 0 < r) (l : r < 1)
    (i : 0 < x) (j : x ≤ y) (w : 0 < b)
    (hits : ∀ᶠ t in 𝓝[>] 0, inputDiagonal q t ≤ lowSheet a r b (inputDiagonal q t) t) :
    FromAbove (fun t : ℝ => rayExcess q a x y t/t^(1+r)) (b*lowRay r x y) := by
  obtain ⟨T,d,u⟩ := low_upper f g l w.le hits
  have v := ((rpow_zero_limit (sub_pos.mpr l)).mul_const (x*y/T)).const_add (b*lowRay r x y)
  rw [zero_mul,add_zero] at v
  refine ⟨_,v,?_⟩
  filter_upwards [self_mem_nhdsWithin,(zoom i).eventually (Ioc_mem_nhdsGT zero_lt_one),
    (zoom (i.trans_le j)).eventually (Ioc_mem_nhdsGT zero_lt_one)] with t p h e
  have st : 0 < t := p
  have out := u ⟨le_of_lt h.1,h.2⟩ ⟨le_of_lt e.1,e.2⟩
  rw [liftedLow,low_scaled g i j st] at out
  apply (div_le_iff₀ (Real.rpow_pos_of_pos st _)).mpr
  rw [add_mul,mul_right_comm (t^(1-r)),← Real.rpow_add st,show 1-r+(1+r) = 2 by ring,Real.rpow_two]
  unfold rayExcess
  simp only [div_eq_mul_inv] at out ⊢
  linarith only [out]

theorem low_limit (f : PowerData q a n c) (g : 0 < r) (l : r < 1)
    (i : 0 < x) (j : x ≤ y) (z : a*y < x) (h : 0 < u)
    (w : Tendsto (fun t : ℝ => lowRay r (inputDiagonal q t) t/t^n) (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun t : ℝ => rayExcess q a x y t/t^(1+r)) (𝓝[>] 0)
      (𝓝 ((1-gammaSlope a)*c/u*lowRay r x y)) := by
  have o := f.slope
  have p : 0 < (1-gammaSlope a)*c/u :=
    div_pos (mul_pos (by linarith [o.base.2]) f.coeff) h
  have lim := f.limit.const_mul (1-gammaSlope a)
  have alg (t : ℝ) : (1-gammaSlope a)*residual q a t =
      inputDiagonal q t-gammaSlope a*(inputDiagonal q t+t) := by
    unfold residual
    linarith only [congrArg (fun s => t*s) o.gamma]
  apply between_coefficients p
  · intro b b0 b1
    apply low_angular_lower f g l i j z b0
    filter_upwards [f.small,(w.const_mul b).eventually_lt lim ((lt_div_iff₀ h).mp b1)]
      with t e d
    rw [low_formula g e.1 e.2.1.le]
    rw [← mul_div_assoc,← mul_div_assoc,alg] at d
    have t0 := e.1.trans e.2.1
    linarith only [(div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos t0 n)).mp d]
  intro b b1
  apply low_angular_upper f g l i j (p.trans b1)
  filter_upwards [f.small,lim.eventually_lt (w.const_mul b) ((div_lt_iff₀ h).mp b1)]
    with t e d
  rw [low_formula g e.1 e.2.1.le]
  rw [← mul_div_assoc,← mul_div_assoc,alg] at d
  have t0 := e.1.trans e.2.1
  linarith only [(div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos t0 n)).mp d]

theorem low_factor (i : 0 < t) (z : 0 ≤ x) (r d : ℝ) :
    lowRay r x t = t^(d*r+1) * ((x/t^d)^r * (1+angularTilt r*(x/t))) := by
  rw [lowRay,Real.rpow_add i,Real.rpow_one,Real.div_rpow z (Real.rpow_nonneg i.le d),
    ← Real.rpow_mul i.le]
  have w := Real.rpow_pos_of_pos i (d*r)
  field_simp

theorem low_positive_law (f : PowerData q a n c) (a0 : 0 < a) (m : n < 2)
    (i : 0 < x) (j : x ≤ y) (z : a*y < x) :
    Tendsto (fun t : ℝ => rayExcess q a x y t/t^n) (𝓝[>] 0)
      (𝓝 ((1-gammaSlope a)*c/(a^(n-1)*(1+angularTilt (n-1)*a))*lowRay (n-1) x y)) := by
  have g := sub_pos.mpr f.power
  have l : n-1 < 1 := by linarith
  have u : 0 < angularTilt (n-1) := div_pos (by linarith) (by linarith)
  have d : Tendsto (fun t => inputDiagonal q t/t) (𝓝[>] 0) (𝓝 a) := f.initial
  have v := (d.rpow_const (Or.inr g.le)).mul
    ((d.const_mul (angularTilt (n-1))).const_add 1)
  have b : 0 < a^(n-1)*(1+angularTilt (n-1)*a) := by positivity
  have e := low_limit f g l i j z b
  rw [add_sub_cancel] at e
  apply e
  apply v.congr'
  filter_upwards [f.small] with t w
  have t0 := w.1.trans w.2.1
  rw [low_factor t0 w.1.le _ 1,Real.rpow_one,one_mul,sub_add_cancel,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos t0 n).ne']

theorem low_zero_law (f : PowerData q 0 n c) (i : 0 < x) (j : x ≤ y) :
    Tendsto (fun t : ℝ => commonBound q (t*x) (t*y)/t^(1+powerIndex n)) (𝓝[>] 0)
      (𝓝 (c^(1/n)*lowRay (powerIndex n) x y)) := by
  have v := alpha_range f.power
  have d : Tendsto (fun t => inputDiagonal q t/t) (𝓝[>] 0) (𝓝 0) := f.initial
  have p : Tendsto (fun t : ℝ => inputDiagonal q t/t^n) (𝓝[>] 0) (𝓝 c) := by
    simpa only [residual,zero_mul,sub_zero] using f.limit
  have w := (p.rpow_const (Or.inr v.1.le)).mul
    ((d.const_mul (angularTilt (powerIndex n))).const_add 1)
  rw [mul_zero,add_zero,mul_one] at w
  have a := Real.rpow_pos_of_pos f.coeff (powerIndex n)
  have r : Tendsto (fun t : ℝ => lowRay (powerIndex n) (inputDiagonal q t) t/t^n)
      (𝓝[>] 0) (𝓝 (c^(powerIndex n))) := by
    apply w.congr'
    filter_upwards [f.small] with t m
    have t0 := m.1.trans m.2.1
    have np := zero_lt_one.trans f.power
    rw [low_factor t0 m.1.le _ n,show n*powerIndex n+1=n by unfold powerIndex;field_simp;ring,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos t0 n).ne']
  have h := low_limit f v.1 v.2 i j (by rw [zero_mul];exact i) a r
  have c0 := f.coeff
  have id : c/c^(powerIndex n) = c^(1/n) := by
    have np := zero_lt_one.trans f.power
    apply (div_eq_iff a.ne').mpr
    rw [← Real.rpow_add c0,show 1/n+powerIndex n=1 by unfold powerIndex;field_simp;ring,
      Real.rpow_one]
  simpa only [rayExcess,gammaSlope,zero_div,zero_mul,sub_zero,one_mul,id] using h

end CommonBounds
