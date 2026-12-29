module

public import CommonBounds.Dilation

/-! # Exact attainable coefficients under increases of a ceiling with fixed germ -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology Set

variable {q f : ℝ → ℝ} {a h k L b : ℝ}

def CoefficientCurve (q : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) :=
  ∀ ⦃x⦄, x ∈ Ioc (0:ℝ) 1 → Tendsto (normalRatio (trimGap q x) a) (𝓝[>] 0) (𝓝 (f x))

theorem coefficient_curve (s : Slope q a) (l : Tendsto (normalRatio q a) (𝓝[>] 0) (𝓝 L)) :
    ∃ f, CoefficientCurve q a f := by
  let val (h : ℝ) := if z : h ∈ Ioc (0:ℝ) 1 then
    Classical.choose (trimmed_limit s l z.1 z.2) else 0
  refine ⟨val,?_⟩
  intro x i
  rw [show val x = Classical.choose (trimmed_limit s l i.1 i.2) by unfold val;rw [dite_eq_left i]]
  exact (Classical.choose_spec (trimmed_limit s l i.1 i.2)).2

theorem CoefficientCurve.continuous (e : CoefficientCurve q a f) (s : Slope q a) :
    ContinuousOn f (Ioc (0:ℝ) 1) := by
  intro x i
  let p := criticalExponent a-1
  let g (y : ℝ) := x^p*f x/y^p
  have l : ContinuousAt g x := by
    exact continuousAt_const.div (continuousAt_id.rpow_const (Or.inl i.1.ne'))
      (Real.rpow_pos_of_pos i.1 p).ne'
  have c : Tendsto g (𝓝[Ioc (0:ℝ) 1] x) (𝓝 (f x)) := by
    rw [← show g x = f x from mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos i.1 p).ne']
    exact l.continuousWithinAt
  have u : ∀ᶠ y in 𝓝[Ioc (0:ℝ) 1] x,
      min (f x) (g y) ≤ f y ∧ f y ≤ max (f x) (g y) := by
    filter_upwards [self_mem_nhdsWithin] with y j
    have hp := Real.rpow_pos_of_pos j.1 p
    rcases le_total x y with h|h
    · have w := trim_order s i.1 h (e j) (e i)
      exact ⟨(min_le_right _ _).trans ((div_le_iff₀' hp).mpr w.2),
        w.1.trans (le_max_left _ _)⟩
    have w := trim_order s j.1 h (e i) (e j)
    exact ⟨(min_le_left _ _).trans w.1,
      ((le_div_iff₀' hp).mpr w.2).trans (le_max_right _ _)⟩
  have d : Tendsto (fun _ => f x) (𝓝[Ioc (0:ℝ) 1] x) (𝓝 (f x)) := tendsto_const_nhds
  have v := d.min c
  have w := d.max c
  rw [min_self] at v
  rw [max_self] at w
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' v w (u.mono fun _ h => h.1)
    (u.mono fun _ h => h.2)

theorem CoefficientCurve.floor (e : CoefficientCurve q a f) (s : Slope q a)
    {t : ℝ} (i : t ∈ Ioc (0:ℝ) 1) :
    let z := (1-2*gammaSlope a)/2
    z/t^(criticalExponent a-1) ≤ f (z*t) := by
  intro z
  have zp : 0 < z := by unfold z; linarith [s.base.2]
  have zu : z ≤ 1 := by unfold z; linarith [s.base.1]
  let h := z*t
  have h0 := mul_pos zp i.1
  have ht : h ≤ t := mul_le_of_le_one_left i.1.le zu
  have v := s.trim h0
  have x : UnitPt t := ⟨i.1.le,i.2⟩
  have j : UnitPt (t-h) := ⟨sub_nonneg.mpr ht,(sub_le_self _ h0.le).trans i.2⟩
  have y := sub_le_self t h0.le
  obtain ⟨F,w,o⟩ := v.tent.attain j x y (by
    intro r _ _ _
    rw [sub_sub_cancel]
    exact min_le_right _ _)
  have k := convex_ceiling v.tent
  have c := (o.ge.trans (k.2.1 w j x)).trans (k.1.mono_x j.1 y x.2 x)
  apply le_trans _ (v.normal_bound (e ⟨h0,ht.trans i.2⟩) i.1 i.2)
  rw [normalRatio,diagonalExcess,Real.rpow_sub_one i.1.ne',div_div_eq_mul_div,
    div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos i.1 _)]
  change z*t ≤ commonBound (trimGap q h) t t - 2*gammaSlope a*t
  unfold h z at *
  linarith only [c]

theorem CoefficientCurve.one (e : CoefficientCurve q a f) (s : Slope q a)
    (l : Tendsto (normalRatio q a) (𝓝[>] 0) (𝓝 L)) : f 1 = L := by
  have w := e (show 1 ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩)
  have g := s.trim zero_lt_one
  refine le_antisymm (slope_order g s w l ?_) (slope_order s g l w (fun t _ => trim_larger q 1 t))
  intro t i
  exact (s.tent.trim_same i i.2).le

theorem CoefficientCurve.onto (e : CoefficientCurve q a f) (s : Slope q a)
    (l : Tendsto (normalRatio q a) (𝓝[>] 0) (𝓝 L)) (lb : L ≤ b) :
    ∃ h ∈ Ioc (0:ℝ) 1, f h = b := by
  let z := (1-2*gammaSlope a)/2
  have zp : 0 < z := by unfold z; linarith [s.base.2]
  have zu : z ≤ 1 := by unfold z; linarith [s.base.1]
  have m := (rpow_zero_limit (show 0 < criticalExponent a-1 by linarith [s.crit.1])).const_mul b
  obtain ⟨t,i,u⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (m.eventually_lt_const (show b*0 < z by simpa using zp))).exists
  have hi := mul_pos zp i.1
  have hu := (mul_le_of_le_one_left i.1.le zu).trans i.2
  have w : b ≤ f (z*t) :=
    ((le_div_iff₀ (Real.rpow_pos_of_pos i.1 _)).mpr u.le).trans (e.floor s i)
  have sub : Icc (z*t) 1 ⊆ Ioc (0:ℝ) 1 := fun x j => ⟨hi.trans_le j.1,j.2⟩
  obtain ⟨h,j,k⟩ := intermediate_value_Icc' hu ((e.continuous s).mono sub)
    (show b ∈ Icc (f 1) (f (z*t)) from ⟨(e.one s l).le.trans lb,w⟩)
  exact ⟨h,sub j,k⟩

def EnlargesNear (q r : ℝ → ℝ) : Prop :=
  (∀ ⦃t⦄, UnitPt t → inputDiagonal q t ≤ inputDiagonal r t) ∧
    ∃ h, 0 < h ∧ h ≤ 1 ∧ ∀ ⦃t⦄, 0 ≤ t → t ≤ h → inputDiagonal r t = inputDiagonal q t

theorem attainable_coefficients (s : Slope q a) (m : Initial q a)
    (l : Tendsto (normalRatio q a) (𝓝[>] 0) (𝓝 L)) (b : ℝ) :
    L ≤ b ↔ ∃ r, Tent r ∧ EnlargesNear q r ∧ Initial r a ∧
      Tendsto (normalRatio r a) (𝓝[>] 0) (𝓝 b) := by
  constructor
  · intro w
    obtain ⟨f,e⟩ := coefficient_curve s l
    obtain ⟨h,i,u⟩ := e.onto s l w
    have eq : ∀ ⦃t⦄, 0 ≤ t → t ≤ h → inputDiagonal (trimGap q h) t = inputDiagonal q t :=
      fun _ j k => s.tent.trim_same ⟨j,k.trans i.2⟩ k
    refine ⟨trimGap q h,(s.trim i.1).tent,
      ⟨fun _ _ => trim_larger _ _ _,h,i.1,i.2,@eq⟩,?_,u ▸ e i⟩
    apply Tendsto.congr' _ m
    filter_upwards [Ioc_mem_nhdsGT i.1] with t j
    rw [eq j.1.le j.2]
  rintro ⟨r,g,j,_,d⟩
  exact slope_order s ⟨g,s.pos,s.lt,fun _ u => (s.lower u).trans (j.1 u)⟩ l d j.1

end CommonBounds
