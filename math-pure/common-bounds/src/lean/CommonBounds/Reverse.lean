module

public import CommonBounds.Leading

/-! # Sharp comparisons based at the larger coordinate -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def highLevel (a n A b t : ℝ) := 2*gammaSlope a*t + powerCombination (criticalExponent a) n A b t
def highSlope (a n A b t : ℝ) :=
  gammaSlope a + powerCombination (criticalExponent a-1) (n-1) (criticalExponent a*A-b) (n*b) t/2
def criticalMultiplier (a c : ℝ) := criticalExponent a * ((1-gammaSlope a)*c)
def highValue (a n A b x y : ℝ) := highLevel a n A b y-(y-x)*highSlope a n A b y

variable {q : ℝ → ℝ} {a b A B x y R t n c : ℝ}

theorem high_cont (s : Slope q a) (j : 1 < n) (A b : ℝ) :
    Continuous (highLevel a n A b) ∧ Continuous (highSlope a n A b) ∧ highSlope a n A b 0 = gammaSlope a := by
  have m := s.crit.1
  refine ⟨(continuous_id'.const_mul _).add (basis_continuous (by linarith) (by linarith) _ _),
    continuous_const.add ((basis_continuous (by linarith : 1 ≤ criticalExponent a-1)
      (by linarith : 0 ≤ n-1) _ _).div_const _),?_⟩
  rw [highSlope,basis_zero (by linarith : 0 < criticalExponent a-1) (sub_pos.mpr j)]
  ring

theorem high_diff (i : 0 < t) (a n A b : ℝ) :
    HasDerivAt (highLevel a n A b) (2*highSlope a n A b t) t := by
  convert ((hasDerivAt_id' t).const_mul (2*gammaSlope a)).add
    (basis_deriv i (criticalExponent a) n A b) using 1
  · rfl
  unfold highSlope
  ring

theorem high_gap (s : Slope q a) (i : 0 < t) (n A b : ℝ) :
    highValue a n A b (inputDiagonal q t) t - inputDiagonal q t =
    b*(1-a)/2*t^n - (1-highSlope a n A b t)*residual q a t := by
  have w := basis_times i (criticalExponent a) n A b
  unfold highValue highLevel highSlope residual
  linear_combination t*s.gamma - ((1-a)/2)*w -
    (powerCombination (criticalExponent a) n A b t/2)*s.crit.2

theorem target_def (s : Slope q a) (c : ℝ) :
    criticalMultiplier a c * (1-a)/2 = (1-gammaSlope a)*c := by
  unfold criticalMultiplier
  linear_combination ((1-gammaSlope a)*c/2)*s.crit.2

theorem PowerData.target_pos (f : PowerData q a n c) : 0 < criticalMultiplier a c :=
  mul_pos (by linarith [f.slope.crit.1]) (mul_pos (by linarith [f.slope.base.2]) f.coeff)

theorem small_negative (f : PowerData q a n c) (u : b < criticalMultiplier a c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ A, A ≤ 0 →
      highValue a n A b (inputDiagonal q t) t ≤ inputDiagonal q t := by
  obtain ⟨_,v,w⟩ := high_cont f.slope f.power 0 b
  have lim : Tendsto (fun t => 1-highSlope a n 0 b t) (𝓝[>] 0) (𝓝 (1-gammaSlope a)) := by
    rw [← w]
    exact (continuous_const.sub v).continuousAt.continuousWithinAt
  have m : b*(1-a)/2 < (1-gammaSlope a)*c := by
    rw [← target_def f.slope]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right u (sub_pos.mpr f.below)) (by norm_num)
  filter_upwards [f.small,(lim.mul f.limit).eventually_const_lt m] with t d l
  have h := d.1.trans d.2.1
  intro A r
  have k := mul_nonpos_of_nonpos_of_nonneg r
    (Real.rpow_nonneg h.le (criticalExponent a-1))
  have p : highSlope a n A b t ≤ highSlope a n 0 b t := by
    unfold highSlope powerCombination
    linarith only [mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ criticalExponent a by linarith [f.slope.crit.1]) k]
  have z : 0 ≤ residual q a t := sub_nonneg.mpr (f.slope.lower ⟨h.le,d.2.2⟩)
  rw [← mul_div_assoc] at l
  have e := (lt_div_iff₀ (Real.rpow_pos_of_pos h n)).mp l
  linarith only [e,high_gap f.slope h n A b,mul_le_mul_of_nonneg_right p z]

theorem high_lower (f : PowerData q a n c) (b0 : 0 < b) (u : b < criticalMultiplier a c) :
    ∃ A R, 0 < R ∧ ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → 0 < y → y ≤ R → inputDiagonal q y ≤ x →
      highValue a n A b x y ≤ commonBound q x y := by
  obtain ⟨R,j,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (f.hits.and (small_negative f u))
  have r0 : 0 < R := j
  have r1 := (h ⟨j,le_rfl⟩).1.2.2.1
  let A := -(b*powerGap (criticalExponent a) n R)/R^criticalExponent a
  have a0 : A ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg b0.le (gap_pos r0 r1 _ _)))
    (Real.rpow_nonneg r0.le _)
  have m := convex_ceiling f.tent
  have start : highLevel a n A b R ≤ commonBound q R R := by
    apply le_trans _ (universal_floor f.slope m.1 m.2.1 ⟨r0.le,r1⟩)
    rw [highLevel,powerCombination,show A*R^criticalExponent a = -(b*powerGap (criticalExponent a) n R) from
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos r0 _).ne',neg_add_cancel,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith [f.slope.base.2])
      (Real.rpow_nonneg r0.le _))
  refine ⟨A,R,r0,?_⟩
  intro x y _ xy i l g
  have d : highLevel a n A b y ≤ commonBound q y y := by
    apply backward (k:=highSlope a n A b) m.1 i.le l r1
      (high_cont f.slope f.power A b).1 start
    intro t v w
    obtain ⟨⟨r,t0,_,k,k'⟩,e⟩ := h (show t ∈ Ioc 0 R from ⟨i.trans v,w.le⟩)
    exact ⟨_,r.le,t0,k',k,high_diff (i.trans v) _ _ _ _,e A a0⟩
  obtain ⟨⟨r,t0,y1,k,_⟩,e⟩ := h (show y ∈ Ioc 0 R from ⟨i,l⟩)
  have w := m.1.bend.1 i.le y1 r.le g xy y1
  have v := (show highValue a n A b (inputDiagonal q y) y ≤ inputDiagonal q y from e A a0).trans k
  unfold Chord at w
  unfold highValue at v ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr t0)
  linarith only [w,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr g),
    mul_le_mul_of_nonneg_left v (sub_nonneg.mpr xy)]

theorem high_seek (s : Slope q a) (n1 : 1 < n) (a0 : 0 < a) (b0 : 0 < b)
    (g : 0 < R) :
    ∃ T A v, 0 < T ∧ T ≤ R ∧ T ≤ 1 ∧ 0 < A ∧ A*v = b ∧ Coeffs (criticalExponent a) n v ∧
      trialLevel a (criticalExponent a) n A v T = T := by
  obtain ⟨u,p,w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (eventual_coeffs (s.critical_gt a0) n1)
  have u0 : 0 < u := p
  have l : 0 < 1-2*gammaSlope a := by linarith [s.base.2]
  have i : 1 ≤ criticalExponent a-1 := by linarith [s.crit.1]
  have j := sub_pos.mpr n1
  let M := b/u
  have m0 : 0 < M := div_pos b0 u0
  have v := basis_continuous i j.le M b
  have e := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) (v.tendsto 0)
  rw [basis_zero (by linarith : 0 < criticalExponent a-1) j] at e
  obtain ⟨T,k,t⟩ := ((e.eventually_lt_const l).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min g zero_lt_one)))).exists
  obtain ⟨tr,t1⟩ := le_min_iff.mp t.2
  have t0 : 0 < T := t.1
  have z := Real.rpow_pos_of_pos t0 (criticalExponent a-1)
  let A := (1-2*gammaSlope a-b*powerGap (criticalExponent a-1) (n-1) T)/T^(criticalExponent a-1)
  have m : b/u < A := (lt_div_iff₀ z).mpr (by
    change M*T^(criticalExponent a-1) < _
    unfold powerCombination at k
    linarith)
  have d : 0 < A := m0.trans m
  have k0 : 0 < b/A := div_pos b0 d
  have ku : b/A ≤ u := (div_le_iff₀ d).mpr (by linarith [(div_lt_iff₀ u0).mp m])
  have y : A*(b/A) = b := mul_div_cancel₀ b d.ne'
  refine ⟨T,A,b/A,t0,tr,t1,d,y,w ⟨k0,ku⟩,?_⟩
  rw [trialLevel,← basis_shift t0,powerCombination,one_mul]
  have a1 : A*T^(criticalExponent a-1) = 1-2*gammaSlope a-b*powerGap (criticalExponent a-1) (n-1) T :=
    div_mul_cancel₀ _ z.ne'
  linear_combination T*a1 + T*powerGap (criticalExponent a-1) (n-1) T*y

theorem coefficient_unit (s : Slope q a) (b n t : ℝ) :
    b*t^n/criticalExponent a = b*(1-a)/2*t^n := by
  rw [div_eq_iff (by linarith [s.crit.1] : criticalExponent a ≠ 0)]
  linear_combination -(b*t^n/2)*s.crit.2

theorem upper_comparison (s : Slope q a) (a0 : 0 < a) (n2 : 2 ≤ n) (b0 : 0 < b) (r0 : 0 < R)
    (k : ∀ ⦃t⦄, 0 < t → t ≤ R →
      (1-gammaSlope a)*residual q a t ≤ b*t^n/criticalExponent a) :
    ∃ A T, 0 < A ∧ 0 < T ∧ T ≤ 1 ∧ ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → y ≤ T →
      commonBound q x y ≤ highValue a n A b x y := by
  obtain ⟨T,A,v,t0,tr,t1,d,id,h,eq⟩ := high_seek s (by linarith : 1 < n) a0 b0 r0
  have p := h.reverse_profile s n2 d.le t0 t1 eq
  have hit : ∀ ⦃y⦄, 0 ≤ y → y ≤ T →
      0 ≤ trialSlope a (criticalExponent a) n A v y ∧ trialSlope a (criticalExponent a) n A v y ≤ 1 ∧
      inputDiagonal q y ≤ trialLevel a (criticalExponent a) n A v y -
        (y-inputDiagonal q y)*trialSlope a (criticalExponent a) n A v y := by
    intro y i j
    have y1 := j.trans t1
    have z : gammaSlope a ≤ trialSlope a (criticalExponent a) n A v y :=
      (h.slope_at_zero a A).ge.trans (h.increasing d.le le_rfl i y1)
    refine ⟨s.base.1.trans z,(h.increasing d.le i j t1).trans p.endK,?_⟩
    rcases i.eq_or_lt with e|e
    · subst y
      rw [s.tent.diag_zero,trialLevel,basis_zero (by linarith [h.p2] : 0 < criticalExponent a)
        (zero_lt_one.trans h.n1)]
      simp
    have bnd := k e (j.trans tr)
    rw [coefficient_unit s] at bnd
    have g := s.trial_gap e n A v
    rw [id] at g
    unfold residual at bnd
    linarith only [bnd,g,mul_le_mul_of_nonneg_right z
      (sub_nonneg.mpr (s.lower ⟨i,y1⟩))]
  have g := s.tent.least_separate.2.2 p.finish (reverse_covers hit)
  refine ⟨A,T,d,t0,t1,?_⟩
  intro x y i j l
  have w := g ⟨i,j.trans (l.trans t1)⟩ ⟨i.trans j,l.trans t1⟩
  rw [outerCap,ite_eq_left (And.intro (j.trans l) l),clipMargins,back_order j] at w
  refine (w.trans (min_le_right _ _)).trans_eq ?_
  rw [← id]
  unfold highValue highSlope highLevel trialLevel trialSlope powerCombination
  ring

theorem high_upper (f : PowerData q a n c) (a0 : 0 < a) (n2 : 2 ≤ n) (u : criticalMultiplier a c < b) :
    ∃ A R, 0 < R ∧ ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → y ≤ R →
      commonBound q x y ≤ highValue a n A b x y := by
  have s := f.slope
  have m : (1-gammaSlope a)*c < b*(1-a)/2 := by
    rw [← target_def s]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right u (sub_pos.mpr f.below)) (by norm_num)
  obtain ⟨r,r0,k⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((f.limit.const_mul (1-gammaSlope a)).eventually_lt_const m)
  have u₀ : ∀ ⦃t⦄, 0 < t → t ≤ r →
      (1-gammaSlope a)*residual q a t ≤ b*t^n/criticalExponent a := by
    intro t e j
    have w : (1-gammaSlope a)*(residual q a t/t^n) < b*(1-a)/2 := k ⟨e,j⟩
    rw [← mul_div_assoc] at w
    rw [coefficient_unit s]
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos e _)).mp w).le
  obtain ⟨A,T,_,i,_,v⟩ := upper_comparison s a0 n2 (f.target_pos.trans u) r0 u₀
  exact ⟨A,T,i,@v⟩

end CommonBounds
