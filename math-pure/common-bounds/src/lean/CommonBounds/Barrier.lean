module

public import CommonBounds.PowerGap

/-! # The diagonal barriers at the critical exponent -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology

def trialLevel (a p n A c t : ℝ) := 2*gammaSlope a*t + A*powerCombination p n 1 c t

def trialSlope (a p n A c t : ℝ) :=
  gammaSlope a + A/2 * powerCombination (p-1) (n-1) (p*1-c) (n*c) t

def trialRate (p n A c t : ℝ) :=
  A/2 * powerCombination (p-1-1) (n-1-1) ((p-1)*(p*1-c)-n*c) ((n-1)*(n*c)) t

structure Coeffs (p n c : ℝ) : Prop where
  p2 : 2 < p
  n1 : 1 < n
  c0 : 0 < c
  first : 0 < p*1-c
  second : 0 < (p-1)*(p*1-c)-n*c
  third : 0 < (p-1-1)*((p-1)*(p*1-c)-n*c)-(n-1)*(n*c)

variable {a p n A c x y R t : ℝ} {q : ℝ → ℝ}

theorem eventual_coeffs (i : 2 < p) (j : 1 < n) : ∀ᶠ t : ℝ in 𝓝[>] 0, Coeffs p n t := by
  let f (t : ℝ) := p*1-t
  let g (t : ℝ) := (p-1)*f t-n*t
  let h (t : ℝ) := (p-1-1)*g t-(n-1)*(n*t)
  have u : Continuous f := continuous_const.sub continuous_id'
  have v : Continuous g := (u.const_mul _).sub (continuous_id'.const_mul _)
  have w : Continuous h := (v.const_mul _).sub ((continuous_id'.const_mul _).const_mul _)
  have v0 : 0 < f 0 := by unfold f; linarith
  have v1 : 0 < g 0 := by
    unfold g
    rw [mul_zero,sub_zero]
    exact mul_pos (by linarith) v0
  have v2 : 0 < h 0 := by
    unfold h
    rw [mul_zero,mul_zero,sub_zero]
    exact mul_pos (by linarith) v1
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, Coeffs p n t := by
    filter_upwards [self_mem_nhdsWithin,
      tendsto_const_nhds.eventually_lt (tendsto_nhdsWithin_of_tendsto_nhds (u.tendsto 0)) v0,
      tendsto_const_nhds.eventually_lt (tendsto_nhdsWithin_of_tendsto_nhds (v.tendsto 0)) v1,
      tendsto_const_nhds.eventually_lt (tendsto_nhdsWithin_of_tendsto_nhds (w.tendsto 0)) v2]
      with t l r s d
    exact ⟨i,j,l,r,s,d⟩
  exact e

theorem choose_coeffs (i : 2 < p) (j : 1 < n) : ∃ c, Coeffs p n c :=
  (eventual_coeffs i j).exists

theorem Coeffs.level (h : Coeffs p n c) (a A R : ℝ) :
    Smooth R (trialLevel a p n A c) (fun t => 2*trialSlope a p n A c t) := by
  have i : 1 ≤ p := by linarith [h.p2]
  have j : 0 ≤ n := zero_le_one.trans h.n1.le
  refine ⟨(continuous_id'.const_mul _).add ((basis_continuous i j _ _).const_mul A),?_⟩
  intro t l _
  convert ((hasDerivAt_id' t).const_mul (2*gammaSlope a)).add
    ((basis_deriv l p n 1 c).const_mul A) using 1
  · rfl
  unfold trialSlope
  ring

theorem Coeffs.slope (h : Coeffs p n c) (a A R : ℝ) :
    Smooth R (trialSlope a p n A c) (trialRate p n A c) := by
  have i : 1 ≤ p-1 := by linarith [h.p2]
  have j := sub_nonneg.mpr h.n1.le
  refine ⟨continuous_const.add ((basis_continuous i j _ _).const_mul _),?_⟩
  intro t l _
  exact ((basis_deriv l (p-1) (n-1) (p*1-c) (n*c)).const_mul (A/2)).const_add (gammaSlope a)

theorem Coeffs.rate_pos (h : Coeffs p n c) (a0 : 0 ≤ A) (t0 : 0 < t) (t1 : t ≤ 1) :
    0 ≤ trialRate p n A c t :=
  mul_nonneg (by positivity : 0 ≤ A/2) (basis_nonneg t0 t1 h.second.le
    (mul_nonneg (sub_nonneg.mpr h.n1.le) (mul_nonneg (zero_le_one.trans h.n1.le) h.c0.le)) _ _)

theorem Coeffs.rate_inc (h : Coeffs p n c) (n2 : 2 ≤ n) (a0 : 0 ≤ A)
    (x0 : 0 < x) (xy : x ≤ y) (y1 : y ≤ 1) :
    trialRate p n A c x ≤ trialRate p n A c y := by
  rcases xy.eq_or_lt with e|e
  · rw [e]
  let f := powerCombination (p-1-1) (n-1-1) ((p-1)*(p*1-c)-n*c) ((n-1)*(n*c))
  let f' := powerCombination (p-1-1-1) (n-1-1-1)
    ((p-1-1)*((p-1)*(p*1-c)-n*c)-(n-1)*(n*c)) ((n-1-1)*((n-1)*(n*c)))
  have dr : ∀ t ∈ Set.Icc x y, HasDerivAt f (f' t) t :=
    fun _ i => basis_deriv (x0.trans_le i.1) _ _ _ _
  obtain ⟨v,l,g⟩ := exists_hasDerivAt_eq_slope f f' e
    (fun _ i => (dr _ i).continuousAt.continuousWithinAt)
    (fun _ i => dr _ ⟨i.1.le,i.2.le⟩)
  have a := (eq_div_iff (sub_pos.mpr e).ne').mp g
  have b : 0 ≤ f' v :=
    basis_nonneg (x0.trans l.1) (l.2.le.trans y1) h.third.le
      (mul_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr h.n1.le)
        (mul_nonneg (zero_le_one.trans h.n1.le) h.c0.le))) _ _
  exact mul_le_mul_of_nonneg_left
    (show f x ≤ f y by linarith only [a,mul_nonneg b (sub_nonneg.mpr e.le)]) (by positivity)

theorem Slope.critical_gt (h : Slope q a) (i : 0 < a) : 2 < criticalExponent a :=
  (lt_div_iff₀ (sub_pos.mpr h.lt)).mpr (by linarith)

theorem Slope.trial_gap (h : Slope q a) (i : 0 < x) (n A c : ℝ) :
    trialLevel a (criticalExponent a) n A c x - (x-a*x)*trialSlope a (criticalExponent a) n A c x - a*x =
    A*c*(1-a)/2*x^n := by
  have e := basis_times i (criticalExponent a) n 1 c
  unfold trialLevel trialSlope
  linear_combination x*h.gamma - (A*(1-a)/2)*e -
    (A*powerCombination (criticalExponent a) n 1 c x/2)*h.crit.2

theorem Coeffs.slope_at_zero (h : Coeffs p n c) (a A : ℝ) : trialSlope a p n A c 0 = gammaSlope a := by
  rw [trialSlope,basis_zero (by linarith [h.p2] : 0 < p-1) (sub_pos.mpr h.n1)]
  ring

theorem Coeffs.increasing (h : Coeffs p n c) (a0 : 0 ≤ A)
    (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) : trialSlope a p n A c x ≤ trialSlope a p n A c y :=
  (h.slope a A 1).inc (fun _ i j => h.rate_pos a0 i j.le) x0 xy y1

theorem Coeffs.trial_nonneg (h : Coeffs p n c) (a0 : 0 ≤ A) (k : 0 ≤ gammaSlope a)
    (i : UnitPt t) : 0 ≤ trialSlope a p n A c t :=
  (k.trans_eq (h.slope_at_zero a A).symm).trans (h.increasing a0 le_rfl i.1 i.2)

theorem Coeffs.reverse_profile (h : Coeffs (criticalExponent a) n c) (s : Slope q a)
    (n2 : 2 ≤ n) (a0 : 0 ≤ A) (r0 : 0 < R) (r1 : R ≤ 1)
    (e : trialLevel a (criticalExponent a) n A c R = R) :
    ReverseProfile R (trialLevel a (criticalExponent a) n A c) (trialSlope a (criticalExponent a) n A c)
      (trialRate (criticalExponent a) n A c) where
  endD := e
  endK := by
    have g := s.trial_gap r0 n A c
    have i : 0 ≤ A*c*(1-a)/2*R^n := by
      have hc := h.c0
      have ha := sub_pos.mpr s.lt
      positivity
    rw [e] at g
    apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr s.lt) r0)
    linarith only [i,g]
  level := h.level a A R
  slope := h.slope a A R
  nonneg := fun _ i j => h.rate_pos a0 i (j.le.trans r1)
  inc := fun _ _ i j l => h.rate_inc n2 a0 i j (l.le.trans r1)

theorem Coeffs.normalize (h : Coeffs (criticalExponent a) n c) (s : Slope q a)
    {R₀ : ℝ} (i : 0 < R₀) (K : ℝ) :
    ∃ R A : ℝ, 0 < R ∧ R ≤ R₀ ∧ R ≤ 1 ∧ 0 < A ∧ K ≤ A*c*(1-a)/2 ∧
      trialLevel a (criticalExponent a) n A c R = R := by
  let f := powerCombination (criticalExponent a-1) (n-1) 1 c
  have p := h.p2
  have u : Continuous f := basis_continuous (by linarith) (sub_nonneg.mpr h.n1.le) 1 c
  have z : f 0 = 0 := basis_zero (by linarith) (sub_pos.mpr h.n1) 1 c
  have lim := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) (u.tendsto 0)).const_mul K
  rw [z,mul_zero] at lim
  have b : 0 < 1-2*gammaSlope a := by linarith [s.base.2]
  have d : 0 < (1-2*gammaSlope a)*c*(1-a)/2 := by
    have e := h.c0
    have m := sub_pos.mpr s.lt
    positivity
  obtain ⟨R,y,l⟩ := ((lim.eventually_lt tendsto_const_nhds d).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min i zero_lt_one)))).exists
  obtain ⟨i₀,i₁⟩ := le_min_iff.mp l.2
  have r0 : 0 < R := l.1
  have k : 0 < f R := add_pos_of_pos_of_nonneg
    (mul_pos one_pos (Real.rpow_pos_of_pos r0 _))
    (mul_nonneg h.c0.le (gap_pos r0 i₁ _ _))
  refine ⟨R,(1-2*gammaSlope a)/f R,r0,i₀,i₁,div_pos b k,?_,?_⟩
  · field_simp
    linarith only [y]
  rw [trialLevel,← basis_shift r0]
  change 2*gammaSlope a*R+(1-2*gammaSlope a)/f R*(R*f R)=R
  field_simp
  ring

end CommonBounds
