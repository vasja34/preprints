import SymplecticTomography.SmoothRanks

/-! Analyticity of the explicit column map, with the tail as an input. -/
noncomputable section
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

namespace SymplecticTomography

variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {A : E → Sq ι} {z r : E → Vec ι} {c : E → ℝ}

theorem at_index (hr : AnalyticAt ℝ r x) (i : ι) : AnalyticAt ℝ (fun t => r t i) x :=
  ((ContinuousLinearMap.proj i : Vec ι →L[ℝ] ℝ).analyticAt _).comp hr

theorem at_entry (ha : AnalyticAt ℝ A x) (i j : ι) :
    AnalyticAt ℝ (fun t => A t i j) x :=
  (linear_analytic (fun M : Sq ι => M i j) (fun _ _ => rfl) (fun _ _ => rfl) _).comp ha

theorem vec_analytic (h : ∀ i, AnalyticAt ℝ (fun t => r t i) x) : AnalyticAt ℝ r x :=
  (analyticAt_pi_iff (f := fun i t => r t i)).mpr h

theorem analytic_dot (hz : AnalyticAt ℝ z x) (hr : AnalyticAt ℝ r x) :
    AnalyticAt ℝ (fun t => z t ⬝ᵥ r t) x :=
  Finset.analyticAt_fun_sum (f := fun i t => z t i * r t i) Finset.univ
    fun i _ => (at_index hz i).fun_mul (at_index hr i)

theorem analytic_apply (ha : AnalyticAt ℝ A x) (hz : AnalyticAt ℝ z x) :
    AnalyticAt ℝ (fun t => A t *ᵥ z t) x := by
  apply vec_analytic
  intro i
  exact analytic_dot (z := fun t => A t i) (vec_analytic fun j => at_entry ha i j) hz

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem analytic_restriction (hr : AnalyticAt ℝ r x) (I : Finset ι) :
    AnalyticAt ℝ (fun t => restrictVec I (r t)) x :=
  vec_analytic fun i => at_index hr i.val

theorem analytic_principal (ha : AnalyticAt ℝ A x) (hp : (A x).PosDef) (I : Finset ι) :
    AnalyticAt ℝ (fun t => (principal (A t) I)⁻¹) x := by
  have hl := linear_analytic (fun M : Sq ι => principal M I)
    (fun _ _ => rfl) (fun _ _ => rfl) (A x)
  exact (analytic_inverse (principal_pos hp I)).comp
    (f := fun t => principal (A t) I) (hl.comp ha)

theorem analytic_lift (ha : AnalyticAt ℝ A x) (hp : (A x).PosDef)
    (hr : AnalyticAt ℝ r x) (I : Finset ι) :
    AnalyticAt ℝ (fun t => liftVec (A t) I (r t)) x := by
  apply vec_analytic
  intro i
  by_cases hi : i ∈ I
  · simp only [liftVec, extend_at hi]
    exact at_index (analytic_apply (analytic_principal ha hp I) (analytic_restriction hr I)) _
  · simp only [liftVec, extend_off hi]
    exact analyticAt_const

theorem analytic_radius (ha : AnalyticAt ℝ A x) (hp : (A x).PosDef)
    (hr : AnalyticAt ℝ r x) (I : Finset ι) :
    AnalyticAt ℝ (fun t => radiusSq (A t) I (r t)) x :=
  analytic_dot (analytic_restriction hr I)
    (analytic_apply (analytic_principal ha hp I) (analytic_restriction hr I))

theorem analytic_column (ha : AnalyticAt ℝ A x) (hp : (A x).PosDef)
    (hc : AnalyticAt ℝ c x) (hk : 0 < c x) (hr : AnalyticAt ℝ r x) (hz : AnalyticAt ℝ z x)
    (I : Finset ι) (hd : radiusSq (A x) I (r x) < 1) :
    AnalyticAt ℝ (fun t => decodeColumn (A t) I (c t) (z t) (r t)) x := by
  have hb : AnalyticAt ℝ (fun t => residual (A t) I (z t)) x :=
    hz.fun_sub (analytic_lift ha hp (analytic_apply ha hz) I)
  have hn : AnalyticAt ℝ (fun t => numerator (A t) I (c t) (z t)) x :=
    hc.fun_add (analytic_dot hb (analytic_apply ha hb))
  have ht : AnalyticAt ℝ (fun t => recoveredScale (A t) I (c t) (z t) (r t)) x :=
    (sqrt_analytic (div_pos (numerator_pos hp hk I (z x)) (sub_pos.mpr hd))).comp
      (f := fun t => numerator (A t) I (c t) (z t) / (1 - radiusSq (A t) I (r t)))
      (hn.fun_div (analyticAt_const.fun_sub (analytic_radius ha hp hr I)) (sub_pos.mpr hd).ne')
  exact hb.fun_add (ht.fun_smul (analytic_lift ha hp hr I))

end SymplecticTomography
