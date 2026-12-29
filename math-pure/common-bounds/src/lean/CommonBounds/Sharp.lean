module

public import CommonBounds.Powers

/-! # A single copula that prevents a better rate -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology Set

def nilTail : Sheet := fun _ _ => 0
def truncated (p r t : ℝ) := (min t r)^p

theorem zero_tail_data : TailData nilTail where
  surface := by
    intro w _
    refine ⟨fun _ _ _ _ _ _ => le_rfl,fun _ _ _ _ _ _ _ _ => le_rfl,
      fun _ _ _ _ _ _ _ _ => le_rfl,?_,fun _ _ _ _ _ _ _ _ _ _ => le_rfl⟩
    constructor <;> intro u _ _ x y z _ _ _ _ <;> simp [Chord,nilTail]
  cap := fun _ _ i j => le_min i j
  scale := fun _ _ _ _ _ _ => (mul_zero _).symm

variable {x y t r p K b : ℝ} {C B : Sheet}

theorem choose_radius (h : 1 < p) : ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ p*r^(p-1) ≤ 1 := by
  have lim := (rpow_zero_limit (sub_pos.mpr h)).const_mul p
  rw [mul_zero] at lim
  obtain ⟨s,a,c⟩ := ((lim.eventually_lt tendsto_const_nhds zero_lt_one).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)))).exists
  exact ⟨s,c.1,c.2,a.le⟩

theorem truncated_track (i : 1 < p) (l : 0 < r) (q : p*r^(p-1) ≤ 1) :
    Track (truncated p r) where
  start := by
    rw [truncated,min_eq_left l.le,Real.zero_rpow (zero_lt_one.trans i).ne']
  inc := by
    intro s t s0 st _
    exact Real.rpow_le_rpow (le_min s0 l.le) (min_le_min st le_rfl) (zero_le_one.trans i.le)
  residual := by
    intro s t s0 st _
    have a := le_min s0 l.le
    have g := min_le_min st (le_refl r)
    have e : min t r - min s r ≤ t-s := by
      rcases le_total s r with d|d
      · rw [min_eq_left d]
        exact sub_le_sub_right (min_le_left _ _) _
      rw [min_eq_right d,min_eq_right (d.trans st),sub_self]
      exact sub_nonneg.mpr st
    unfold truncated
    rcases g.eq_or_lt with k|k
    · rw [k]; linarith
    have pp := zero_le_one.trans i.le
    obtain ⟨z,m,f⟩ := (rpow_level pp r).sec a k (min_le_right _ _)
    have j := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (a.trans m.1.le)
      (m.2.le.trans (min_le_right _ _)) (sub_nonneg.mpr i.le)) pp).trans q
    linarith only [f,e,mul_le_mul_of_nonneg_right j (sub_nonneg.mpr k.le)]

theorem draw_small {T : ℝ → ℝ} (g : Track T) (hx : UnitPt x) (s : x+y ≤ 1) :
    draw T x y = min (T x) y := by
  unfold draw
  rw [max_eq_left (by linarith only [s,(g.range hx).1] : x-T x+y-1 ≤ 0),add_zero]

theorem trunc_near (i : 1 < p) (l : 0 < r) (u : r ≤ 1/2) (q : p*r^(p-1) ≤ 1) :
    Near (One (draw (truncated p r))) nilTail p := by
  refine ⟨1,r,zero_lt_one,l,by linarith,?_⟩
  rintro F rfl x y x0 xr _ yr
  rw [draw_small (truncated_track i l q) ⟨x0,by linarith⟩ (by linarith),
    truncated,min_eq_left xr,nilTail,one_mul,zero_add]
  exact (min_le_left _ _).trans (Real.rpow_le_rpow x0 (le_max_left _ _) (zero_le_one.trans i.le))

theorem nil_from_near (c : Copula C) (h : 1 < p) (g : Near (One C) nilTail p) :
    HasTail C nilTail := by
  have a : Family (One C) := ⟨⟨C,rfl⟩,by rintro _ rfl; exact c⟩
  obtain ⟨D,_,f,j,_⟩ := power_bound a zero_tail_data h g
  intro x y i k
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (j i k)
  · filter_upwards [ray_unit i,ray_unit k,self_mem_nhdsWithin] with t tx ty ht
    exact div_nonneg (c.nonneg tx ty) (le_of_lt ht)
  filter_upwards [ray_unit i,ray_unit k,self_mem_nhdsWithin] with t tx ty ht
  exact div_le_div_of_nonneg_right (f (show One C C from rfl) tx ty) (le_of_lt ht)

theorem singleton_price (i : 1 < p) (l : 0 < r) (u : r ≤ 1/2) (q : p*r^(p-1) ≤ 1)
    (g : Under (draw (truncated p r)) B)
    (s : ∀ ⦃y⦄, 0 ≤ y → y ≤ 1 → Bends 0 1 (fun x => B x y))
    (t0 : 0 < t) (tr : t ≤ r) :
    (t^p)^(1+powerIndex p) ≤ B (t^p) (t^p) := by
  have ht : UnitPt t := ⟨t0.le,by linarith⟩
  have a := Real.rpow_le_self_of_le_one ht.1 ht.2 i.le
  have m : UnitPt (t^p) := ⟨Real.rpow_nonneg t0.le _,a.trans ht.2⟩
  have b := g ht m
  rw [draw_small (truncated_track i l q) ht (by linarith),truncated,min_eq_left tr,min_self] at b
  have k := s m.1 m.2 le_rfl m.1 a ht.2
  unfold Chord at k
  have w : 0 ≤ B 0 (t^p) := ((truncated_track i l q).copula.zeroLeft m).ge.trans (g zero_pt m)
  have c := mul_nonneg (sub_nonneg.mpr a) w
  rw [Real.rpow_add_of_nonneg m.1 zero_le_one (alpha_range i).1.le,Real.rpow_one]
  apply le_of_mul_le_mul_left _ t0
  have z := power_product i t0.le
  linarith only [k,c,mul_le_mul_of_nonneg_left b m.1,congrArg (fun v => t^p*v) z]

/-- The same member obstructs every strictly larger exponent. -/
theorem sharp_rate (i : 1 < p) :
    ∃ F, Copula F ∧ HasTail F nilTail ∧ Near (One F) nilTail p ∧
      ∀ ⦃B⦄, Shaped B → Under F B → ∀ ⦃b⦄, 1+powerIndex p < b → ¬ Near (One B) nilTail b := by
  obtain ⟨v,l,u,q⟩ := choose_radius i
  have d := (truncated_track i l q).copula
  have h := trunc_near i l u q
  refine ⟨_,d,nil_from_near d i h,h,?_⟩
  rintro D s a b e ⟨M,R,_,k,_,fast⟩
  have w := zero_lt_one.trans i
  have lim := ((rpow_zero_limit (sub_pos.mpr e)).comp
    (show Tendsto (fun x : ℝ => x^p) (𝓝[>] 0) (𝓝[>] 0) from
      tendsto_nhdsWithin_iff.mpr ⟨rpow_zero_limit w,eventually_mem_nhdsWithin.mono
        (fun _ z => Real.rpow_pos_of_pos z _)⟩)).const_mul M
  rw [mul_zero] at lim
  obtain ⟨t,g,y⟩ := ((lim.eventually_lt tendsto_const_nhds zero_lt_one).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min l k)))).exists
  have t0 : 0 < t := y.1
  have tv : t ≤ v := (le_min_iff.mp y.2).1
  have n := Real.rpow_pos_of_pos t0 p
  have tr := (Real.rpow_le_self_of_le_one t0.le (show t ≤ 1 by linarith) i.le).trans
    (le_min_iff.mp y.2).2
  have f := fast (show One D D from rfl) n.le tr n.le tr
  rw [nilTail,zero_add,max_self,show (t^p)^b = (t^p)^(b-(1+powerIndex p))*(t^p)^(1+powerIndex p) by
    rw [← Real.rpow_add n,sub_add_cancel]] at f
  change M*(t^p)^(b-(1+powerIndex p)) < 1 at g
  linarith only [f,singleton_price i l u q a s.bend.1 t0 tv,
    mul_lt_mul_of_pos_right g (Real.rpow_pos_of_pos n (1+powerIndex p))]

def delayed (r : ℝ) := draw (rampTrackValue 1 r)
def Delays (C : Sheet) : Prop := ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ C = delayed r

theorem delayed_copula (i : 0 < r) : Copula (delayed r) := (ramp_track zero_le_one i.le).copula

theorem delayed_family : Family Delays := by
  refine ⟨⟨delayed 1,1,zero_lt_one,le_rfl,rfl⟩,?_⟩
  rintro C ⟨z,l,_,rfl⟩
  exact delayed_copula l

theorem individually_zero (h : Delays C) : HasTail C nilTail := by
  obtain ⟨z,i,_,rfl⟩ := h
  apply nil_from_near (delayed_copula i) (show (1:ℝ) < 2 by norm_num)
  refine ⟨1,min z (1/2),zero_lt_one,lt_min i (by norm_num),by
    exact (min_le_right _ _).trans (by norm_num),?_⟩
  rintro F rfl x y x0 hx y0 hy
  obtain ⟨l,v⟩ := le_min_iff.mp hx
  obtain ⟨_,w⟩ := le_min_iff.mp hy
  unfold delayed
  rw [draw_small (ramp_track zero_le_one i.le) ⟨x0,by linarith⟩ (by linarith),
    rampTrackValue,max_eq_left (sub_nonpos.mpr l),min_eq_right zero_le_one,min_eq_left y0,nilTail,
    zero_add,one_mul]
  exact Real.rpow_nonneg (x0.trans (le_max_left _ _)) _

theorem no_common_zero : ¬ ∃ D, Shaped D ∧ Covers Delays D ∧ HasTail D nilTail := by
  rintro ⟨D,_,c,k⟩
  have u := tail_necessary c k zero_lt_one zero_lt_one (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨t,e,a⟩ := (u.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT
    (show (0:ℝ) < 1/2 by norm_num)))).exists
  have l : 0 < t := a.1
  have h : t < 1/2 := a.2
  have j : 0 < t/4 := by linarith
  have b := e (show Delays (delayed (t/4)) from ⟨_,j,by linarith,rfl⟩)
  rw [mul_one,delayed,draw_small (ramp_track zero_le_one j.le) ⟨l.le,by linarith⟩ (by linarith),
    rampTrackValue,max_eq_right (by linarith : 0 ≤ t-t/4),min_eq_right (by linarith : t-t/4 ≤ 1),
    min_eq_left (by linarith : t-t/4 ≤ t),nilTail] at b
  linarith

end CommonBounds
