module

public import CommonBounds.Dose

/-! # Curvature without expanding a power series -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def rateRatio (a t : ℝ) := (1-(1-a+t^a)*slopeRatio a t)/remainingWeight a t
def coreRate (a t : ℝ) := t^a*rateRatio a t/t
def curvatureTest (a t : ℝ) := a*(1-coreSlope a t) - (2-a-a*t^a)*rateRatio a t
def coreBend (a t : ℝ) := t^a*curvatureTest a t/(t^2*remainingWeight a t)
def Good (a t : ℝ) := Inner a t ∧ 0 < rateRatio a t ∧ curvatureTest a t < 0

variable {a t r : ℝ}

theorem ratio_p_zero (h : 0 < a) : rateRatio a 0 = a := by
  rw [rateRatio,remainingWeight,ratio_k_zero h,Real.zero_rpow h.ne',
    min_eq_left (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem ratio_p_cont (h : 0 < a) : Continuous (rateRatio a) :=
  (continuous_const.sub ((continuous_const.add (Real.continuous_rpow_const h.le)).mul
    (ratio_k_cont h))).div (spare_cont h) (fun t => (spare_pos a t).ne')

theorem test_q_cont (h : 0 < a) : Continuous (curvatureTest a) :=
  ((continuous_const.sub (core_k_cont h)).const_mul _).sub
    ((continuous_const.sub ((Real.continuous_rpow_const h.le).const_mul _)).mul (ratio_p_cont h))

theorem good_small (h : 0 < a) (u : a < 1) : ∀ᶠ t in 𝓝[>] 0, Good a t := by
  have e : curvatureTest a 0 < 0 := by
    rw [curvatureTest,core_k_zero h,ratio_p_zero h,Real.zero_rpow h.ne']
    nlinarith
  have d : 0 < rateRatio a 0 := (ratio_p_zero h).symm ▸ h
  have i := (rpow_zero_limit h).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  exact ((eventually_mem_set.mpr (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).and i).and (eventually_nhdsWithin_of_eventually_nhds
    (((ratio_p_cont h).continuousAt.eventually (lt_mem_nhds d)).and
      ((test_q_cont h).continuousAt.eventually (gt_mem_nhds e))))

theorem product_diff {d k f : ℝ → ℝ} {j m l : ℝ}
    (diff : HasDerivAt d j t) (fd : HasDerivAt f l t) (z : d t ≠ 0)
    (eq : ∀ᶠ s in 𝓝 t, d s*k s = f s) (val : d t*m + j*k t = l) :
    HasDerivAt k m t := by
  have v : m = (l*d t-f t*j)/d t^2 := by
    rw [← val,← eq.self_of_nhds]
    field_simp
    ring
  rw [v]
  apply (fd.div diff z).congr_of_eventuallyEq
  filter_upwards [eq, diff.continuousAt.eventually_ne z] with s e n
  exact (eq_div_iff n).mpr (by rw [mul_comm,e])

theorem Inner.door_diff (i : Inner a t) : HasDerivAt (changePower a) ((1-a)/t^a) t := by
  have x := Real.hasDerivAt_rpow_const (p:=1-a) (Or.inl i.1.ne')
  rw [show 1-a-1 = -a by ring,Real.rpow_neg i.1.le,← div_eq_mul_inv] at x
  exact x

theorem Inner.norm (i : Inner a t) :
    t*coreRate a t = t^a*rateRatio a t :=
  mul_div_cancel₀ _ i.1.ne'

theorem Inner.balance (i : Inner a t) :
    (1-t^a)*(t*coreRate a t) = t^a-(1-a+t^a)*coreSlope a t := by
  rw [i.norm,rateRatio,coreSlope,← i.spare]
  have j := spare_pos a t
  field_simp

theorem Inner.slope (h : 0 < a) (i : Inner a t) :
    HasDerivAt (coreSlope a) (coreRate a t) t := by
  apply product_diff (i.door_diff.sub (hasDerivAt_id' t))
    ((hasDerivAt_id' t).sub (i.diff h)) (sub_pos.mpr i.wide).ne'
  · filter_upwards [i.nb h] with s j
    exact eq_sub_of_add_eq' j.level
  change (changePower a t-t)*coreRate a t + ((1-a)/t^a-1)*coreSlope a t = 1-2*coreSlope a t
  have pos := Real.rpow_pos_of_pos i.1 a
  field_simp
  linear_combination i.balance + coreRate a t * i.product

theorem Inner.bend (h : 0 < a) (i : Inner a t) :
    HasDerivAt (coreRate a) (coreBend a t) t := by
  have e := Real.hasDerivAt_rpow_const (p:=a) (Or.inl i.1.ne')
  rw [Real.rpow_sub_one i.1.ne'] at e
  apply product_diff (((e.const_sub 1).mul (hasDerivAt_id' t)))
    (e.sub ((e.const_add (1-a)).mul (i.slope h)))
    (mul_pos (show 0 < 1-t^a by linarith [i.2]) i.1).ne'
  · filter_upwards [i.nb h] with s j
    simpa only [Pi.mul_apply,Pi.sub_apply, mul_assoc] using j.balance
  simp only [Pi.mul_apply,coreBend,coreRate,curvatureTest,i.spare]
  have tp := i.1
  have pw : 0 < 1-t^a := by linarith [i.2]
  field_simp
  ring

theorem fitted (h : 0 < a) (f : ∀ ⦃t⦄, 0 < t → t ≤ r → Good a t) :
    Profile r (coreLevel a) (coreSlope a) (coreRate a) := by
  refine ⟨core_d_zero a, (core_k_zero h).ge, ⟨core_d_cont h, fun _ t u => (f t u.le).1.diff h⟩,
    ⟨core_k_cont h, fun _ t u => (f t u.le).1.slope h⟩, ?_,?_⟩
  · intro s i j
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg i.le _) (f i j.le).2.1.le) i.le
  intro x y i j l
  rcases j.eq_or_lt with e|e
  · rw [e]
  have der : ∀ t ∈ Icc x y, HasDerivAt (coreRate a) (coreBend a t) t :=
    fun _ v => (f (i.trans_le v.1) (v.2.trans l.le)).1.bend h
  obtain ⟨w,g,b⟩ := exists_hasDerivAt_eq_slope (coreRate a) (coreBend a) e
    (fun _ v => (der _ v).continuousAt.continuousWithinAt)
    (fun _ v => der _ (Ioo_subset_Icc_self v))
  have m := f (i.trans g.1) (g.2.trans l).le
  have q : coreBend a w ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg m.1.1.le _)
      m.2.2.le) (mul_nonneg (sq_nonneg _) (spare_pos _ _).le)
  have eq := (eq_div_iff (sub_pos.mpr e).ne').mp b
  exact sub_nonpos.mp (eq ▸ mul_nonpos_of_nonpos_of_nonneg q (sub_pos.mpr e).le)

end CommonBounds
