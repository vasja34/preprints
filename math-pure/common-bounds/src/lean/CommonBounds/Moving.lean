module

public import CommonBounds.Distant

/-! # Moving cuts next to the end of the forced region -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology Set

structure Approach (v : ℝ → ℝ) (a n d : ℝ) : Prop where
  band : ∀ᶠ t in 𝓝[>] 0, 0 ≤ v t ∧ v t ≤ t
  limit : Tendsto (fun t : ℝ => (v t-a*t)/t^n) (𝓝[>] 0) (𝓝 d)

def edgeValue (v : ℝ → ℝ) (a n : ℝ) (F : Sheet) (t : ℝ) :=
  (F (v t) t-gammaSlope a*(v t+t))/t^n

variable {v q : ℝ → ℝ} {a b c d t w r n A : ℝ}

theorem Approach.ratio (h : Approach v a n d) (i : 1 < n) :
    Tendsto (fun t => v t / t) (𝓝[>] 0) (𝓝 a) := by
  have g := (h.limit.mul (rpow_zero_limit (sub_pos.mpr i))).add_const a
  rw [mul_zero,zero_add] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with t m
  have t0 : 0 < t := m
  rw [Real.rpow_sub_one t0.ne']
  have tp := Real.rpow_pos_of_pos t0 n
  field_simp
  ring

theorem Approach.at_cap (h : Approach v a n d) (s : Slope q a) :
    Tendsto (fun t => (v t-gammaSlope a*(v t+t))/t^n) (𝓝[>] 0) (𝓝 ((1-gammaSlope a)*d)) := by
  apply (h.limit.const_mul (1-gammaSlope a)).congr'
  filter_upwards with t
  rw [← mul_div_assoc]
  congr 1
  linarith only [congrArg (fun z => z*t) s.gamma]

theorem Approach.capped (h : Approach v a n d) (s : Slope q a) {F : Sheet}
    (u : Tendsto (edgeValue v a n F) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (edgeValue v a n (clipMargins F)) (𝓝[>] 0) (𝓝 (min ((1-gammaSlope a)*d) w)) := by
  apply ((h.at_cap s).min u).congr'
  filter_upwards [h.band,self_mem_nhdsWithin] with t m e
  have t0 : 0 < t := e
  unfold edgeValue clipMargins
  rw [min_eq_left m.2,min_div_div_right (Real.rpow_nonneg t0.le _),min_sub_sub_right]

theorem edge_order {F H : Sheet}
    (e : ∀ᶠ t : ℝ in 𝓝[>] 0, F (v t) t ≤ H (v t) t) (a n : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, edgeValue v a n F t ≤ edgeValue v a n H t := by
  filter_upwards [e,self_mem_nhdsWithin] with t u i
  have t0 : 0 < t := i
  exact div_le_div_of_nonneg_right (sub_le_sub u le_rfl) (Real.rpow_nonneg t0.le _)

theorem edge_squeeze (h : Approach v a n d) (f : PowerData q a n c)
    {z B : ℝ} (p : 0 < B)
    (below : ∀ b, 0 < b → b < B → ∃ J, Tendsto (edgeValue v a n J) (𝓝[>] 0) (𝓝 (b*z)) ∧
      ∀ᶠ t in 𝓝[>] 0, min (v t) (J (v t) t) ≤ commonBound q (v t) t)
    (above : ∀ b, B < b → ∃ J, Tendsto (edgeValue v a n J) (𝓝[>] 0) (𝓝 (b*z)) ∧
      ∀ᶠ t in 𝓝[>] 0, commonBound q (v t) t ≤ J (v t) t) :
    Tendsto (edgeValue v a n (commonBound q)) (𝓝[>] 0) (𝓝 (min ((1-gammaSlope a)*d) (B*z))) := by
  have ctn : Continuous (fun u => min ((1-gammaSlope a)*d) (u*z)) :=
    continuous_const.min (continuous_id'.mul continuous_const)
  apply tendsto_order.mpr
  constructor
  · intro r m
    have k : Tendsto (fun u => min ((1-gammaSlope a)*d) (u*z)) (𝓝[<] B)
        (𝓝 (min ((1-gammaSlope a)*d) (B*z))) := ctn.continuousAt.continuousWithinAt
    obtain ⟨u,⟨i,j⟩,w⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT p)).and
      (k.eventually_const_lt m)).exists
    obtain ⟨J,l,comp⟩ := below u i j
    have ord : ∀ᶠ t in 𝓝[>] 0, clipMargins J (v t) t ≤ commonBound q (v t) t := by
      filter_upwards [h.band,comp] with t bnd u
      rwa [clipMargins,min_eq_left bnd.2]
    exact (((h.capped f.slope l).eventually_const_lt w).and (edge_order ord a n)).mono
      fun _ e => e.1.trans_le e.2
  intro r m
  have k : Tendsto (fun u => min ((1-gammaSlope a)*d) (u*z)) (𝓝[>] B)
      (𝓝 (min ((1-gammaSlope a)*d) (B*z))) := ctn.continuousAt.continuousWithinAt
  obtain ⟨u,i,w⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin :
    Ioi B ∈ 𝓝[>] B)).and (k.eventually_lt_const m)).exists
  obtain ⟨J,l,comp⟩ := above u i
  have ord : ∀ᶠ t in 𝓝[>] 0, commonBound q (v t) t ≤ clipMargins J (v t) t := by
    filter_upwards [h.band,comp,Ioc_mem_nhdsGT zero_lt_one] with t bnd u m
    have s := (convex_ceiling f.tent).1
    rw [clipMargins,min_eq_left bnd.2]
    exact le_min (s.le_x ⟨bnd.1,bnd.2.trans m.2⟩ ⟨m.1.le,m.2⟩) u
  exact (((h.capped f.slope l).eventually_lt_const w).and (edge_order ord a n)).mono
    fun _ e => e.2.trans_lt e.1

theorem edge_forward {l m : ℝ}
    (h : Approach v a n d) (f : PowerData q a n c)
    (g : 0 < r) (l1 : r < 1) (p : 0 < l) (e : l*r+1 = n)
    (m1 : Tendsto (fun t : ℝ => v t / t^l) (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun t : ℝ => lowRay r (v t) t/t^n) (𝓝[>] 0)
      (𝓝 (m^r*(1+angularTilt r*a))) ∧
    Tendsto (fun t : ℝ => v t*t/t^n) (𝓝[>] 0) (𝓝 0) := by
  have m2 := h.ratio f.power
  constructor
  · apply ((m1.rpow_const (Or.inr g.le)).mul ((m2.const_mul (angularTilt r)).const_add 1)).congr'
    filter_upwards [h.band,self_mem_nhdsWithin] with t w i
    have t0 : 0 < t := i
    rw [low_factor t0 w.1 _ l,e,mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos t0 n).ne']
  have k := m1.mul (rpow_zero_limit (show 0 < l+1-n by nlinarith))
  rw [mul_zero] at k
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with t i
  have t0 : 0 < t := i
  rw [Real.rpow_sub t0,Real.rpow_add t0,Real.rpow_one]
  have tl := Real.rpow_pos_of_pos t0 l
  field_simp

theorem edge_low (h : Approach v a n d) (f : PowerData q a n c)
    (g : 0 < r) (l : r < 1) {u z : ℝ} (u0 : 0 < u)
    (ct : Tendsto (fun t : ℝ => lowRay r (inputDiagonal q t) t/t^n) (𝓝[>] 0) (𝓝 u))
    (vt : Tendsto (fun t : ℝ => lowRay r (v t) t/t^n) (𝓝[>] 0) (𝓝 z))
    (pen : Tendsto (fun t : ℝ => v t*t/t^n) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (edgeValue v a n (commonBound q)) (𝓝[>] 0)
      (𝓝 (min ((1-gammaSlope a)*d) ((1-gammaSlope a)*c/u*z))) := by
  have o := f.slope
  have p : 0 < (1-gammaSlope a)*c/u :=
    div_pos (mul_pos (by linarith [o.base.2]) f.coeff) u0
  have lim := f.limit.const_mul (1-gammaSlope a)
  have alg (t : ℝ) : (1-gammaSlope a)*residual q a t =
      inputDiagonal q t-gammaSlope a*(inputDiagonal q t+t) := by
    unfold residual
    linarith only [congrArg (fun s => t*s) o.gamma]
  have cmp (b : ℝ) :
      Tendsto (edgeValue v a n (lowSheet a r b)) (𝓝[>] 0) (𝓝 (b*z)) := by
    apply (vt.const_mul b).congr'
    filter_upwards [h.band] with t i
    rw [edgeValue,← mul_div_assoc]
    rcases i.1.eq_or_lt with m|m
    · rw [← m,lowSheet,fan_order (m.le.trans i.2),lowLevel,lowSlope,lowRay,
        Real.zero_rpow g.ne',Real.zero_rpow (show 1+r ≠ 0 by linarith)]
      ring
    rw [low_formula g m i.2]
    ring
  apply edge_squeeze h f p
  · intro b b0 b1
    have y : ∀ᶠ t in 𝓝[>] 0, lowSheet a r b (inputDiagonal q t) t ≤ inputDiagonal q t := by
      filter_upwards [f.small,(ct.const_mul b).eventually_lt lim ((lt_div_iff₀ u0).mp b1)]
        with t i w
      rw [low_formula g i.1 i.2.1.le]
      rw [← mul_div_assoc,← mul_div_assoc,alg] at w
      linarith only [(div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos (i.1.trans i.2.1) n)).mp w]
    obtain ⟨R,lR,vR⟩ := forward_floor f g l b0.le y
    refine ⟨_,cmp b,?_⟩
    filter_upwards [h.band,f.small,Ioc_mem_nhdsGT lR] with t i j k
    rcases i.1.eq_or_lt with e|e
    · exact (min_le_left _ _).trans (e.ge.trans ((convex_ceiling f.tent).1.nonneg
        ⟨i.1,i.2.trans j.2.2⟩ ⟨k.1.le,j.2.2⟩))
    exact vR e (i.2.trans k.2) i.2 j.2.2
  intro b b1
  have y : ∀ᶠ t in 𝓝[>] 0, inputDiagonal q t ≤ lowSheet a r b (inputDiagonal q t) t := by
    filter_upwards [f.small,lim.eventually_lt (ct.const_mul b) ((div_lt_iff₀ u0).mp b1)]
      with t i w
    rw [low_formula g i.1 i.2.1.le]
    rw [← mul_div_assoc,← mul_div_assoc,alg] at w
    linarith only [(div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos (i.1.trans i.2.1) n)).mp w]
  obtain ⟨R,_,vR⟩ := low_upper f g l (p.trans b1).le y
  refine ⟨liftedLow a r b R,?_,?_⟩
  · have k := (cmp b).add (pen.div_const R)
    rw [zero_div,add_zero] at k
    apply k.congr'
    filter_upwards with t
    unfold edgeValue liftedLow
    ring
  filter_upwards [h.band,Ioc_mem_nhdsGT zero_lt_one] with t i j
  exact vR ⟨i.1,i.2.trans j.2⟩ ⟨j.1.le,j.2⟩

theorem edge_high (h : Approach v a n d) (f : PowerData q a n c)
    (a0 : 0 < a) (n2 : 2 ≤ n) :
    Tendsto (edgeValue v a n (commonBound q)) (𝓝[>] 0)
      (𝓝 (min ((1-gammaSlope a)*d) ((1-gammaSlope a)*c))) := by
  have s := f.slope
  have comp (A b : ℝ) :
      Tendsto (edgeValue v a n (highValue a n A b)) (𝓝[>] 0) (𝓝 (b*((1-a)/2))) := by
    obtain ⟨_,cont,zero⟩ := high_cont s f.power A b
    have g := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) (cont.tendsto 0)
    rw [zero] at g
    have k := ((g.sub_const (gammaSlope a)).mul h.limit).const_add (b*((1-a)/2))
    rw [sub_self,zero_mul,add_zero] at k
    apply k.congr'
    filter_upwards [self_mem_nhdsWithin] with t i
    have t0 : 0 < t := i
    have tp := Real.rpow_pos_of_pos t0 n
    rw [edgeValue,← mul_div_assoc (_ - _) (v t-a*t),add_div' _ _ _ tp.ne']
    congr 1
    have u := high_gap s t0 n A b
    unfold highValue residual at u
    unfold highValue
    linear_combination -u + t*s.gamma
  rw [← target_def s c, mul_div_assoc]
  apply edge_squeeze h f f.target_pos
  · intro b b0 b1
    obtain ⟨A,R,r0,m⟩ := high_lower f b0 b1
    refine ⟨_,comp A b,?_⟩
    filter_upwards [h.band,f.hits,Ioc_mem_nhdsGT r0] with t i j r
    rcases le_total (inputDiagonal q t) (v t) with l|l
    · exact (min_le_right _ _).trans (m i.1 i.2 r.1 r.2 l)
    have v1 := j.2.1.le.trans j.2.2.1
    have k := (convex_ceiling f.tent).1.lip_x i.1 l v1 ⟨r.1.le,j.2.2.1⟩
    exact (min_le_left _ _).trans (by linarith only [k,j.2.2.2.1])
  intro b b1
  obtain ⟨A,R,r0,m⟩ := high_upper f a0 n2 b1
  refine ⟨_,comp A b,?_⟩
  filter_upwards [h.band,Ioc_mem_nhdsGT r0] with t i j
  exact m i.1 i.2 j.2

theorem PowerData.diag_approach (f : PowerData q a n c) : Approach (inputDiagonal q) a n c :=
  ⟨f.small.mono fun _ i => ⟨i.1.le,i.2.1.le⟩,f.limit⟩

theorem moving_positive (f : PowerData q a n c) (a0 : 0 < a) (h : Approach v a n d) :
    Tendsto (edgeValue v a n (commonBound q)) (𝓝[>] 0) (𝓝 ((1-gammaSlope a)*min d c)) := by
  rw [mul_min_of_nonneg _ _ (show 0 ≤ 1-gammaSlope a by linarith [f.slope.base.2])]
  rcases le_or_gt 2 n with j|j
  · exact edge_high h f a0 j
  have g := sub_pos.mpr f.power
  have l : n-1 < 1 := by linarith
  have u : 0 < angularTilt (n-1) := div_pos (by linarith) (by linarith)
  have e : 0 < a^(n-1)*(1+angularTilt (n-1)*a) := by positivity
  have m {z : ℝ → ℝ} {y : ℝ} (p : Approach z a n y) : Tendsto (fun t : ℝ => z t/t^(1:ℝ))
      (𝓝[>] 0) (𝓝 a) := by simpa using p.ratio f.power
  have b := edge_forward f.diag_approach f g l zero_lt_one (by ring) (m f.diag_approach)
  have k := edge_forward h f g l zero_lt_one (by ring) (m h)
  have w := edge_low h f g l e b.1 k.1 k.2
  rwa [div_mul_cancel₀ _ e.ne'] at w

theorem moving_zero (f : PowerData q 0 n c) (h : Approach v 0 n d) :
    Tendsto (fun t : ℝ => commonBound q (v t) t/t^n) (𝓝[>] 0)
      (𝓝 (min d (c^(1/n)*d^(powerIndex n)))) := by
  have g := alpha_range f.power
  have l := zero_lt_one.trans f.power
  have e : n*powerIndex n+1=n := by unfold powerIndex; field_simp; ring
  have m {z : ℝ → ℝ} {y : ℝ} (p : Approach z 0 n y) : Tendsto (fun t : ℝ => z t/t^n)
      (𝓝[>] 0) (𝓝 y) := by simpa only [zero_mul,sub_zero] using p.limit
  have b := edge_forward f.diag_approach f g.1 g.2 l e (m f.diag_approach)
  have k := edge_forward h f g.1 g.2 l e (m h)
  simp only [mul_zero,add_zero,mul_one] at b k
  have a := Real.rpow_pos_of_pos f.coeff (powerIndex n)
  have w := edge_low h f g.1 g.2 a b.1 k.1 k.2
  have id : c/c^(powerIndex n) = c^(1/n) := by
    apply (div_eq_iff a.ne').mpr
    rw [← Real.rpow_add f.coeff,show 1/n+powerIndex n=1 by unfold powerIndex; field_simp; ring,
      Real.rpow_one]
  unfold edgeValue at w
  simpa only [gammaSlope,zero_div,zero_mul,sub_zero,one_mul,id] using w

theorem Approach.nonnegative (h : Approach v 0 n d) : 0 ≤ d := by
  apply ge_of_tendsto h.limit
  filter_upwards [h.band,self_mem_nhdsWithin] with t i z
  have t0 : 0 < t := z
  rw [zero_mul,sub_zero]
  exact div_nonneg i.1 (Real.rpow_nonneg t0.le _)
end CommonBounds
