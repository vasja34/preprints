import NoisyTomography.Bounds

/-! Compact sublevel sets with explicit bounds on trace and determinant. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

open scoped Matrix.Norms.Elementwise
variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}


def guardRadius (V : μ → Label ι) (l : ℝ) (y : Vec μ) (c : ℝ) :=
  let k := quadratic V l 1 1
  4*k + k*(4*c+2*l*normSq y)+1

theorem trace_guard (h : ConvexRange V l) (hx : X.PosDef) {c : ℝ}
    (hc : loss V l y X ≤ c) : trace X ≤ guardRadius V l y c := by
  let k := quadratic V l 1 1
  have hk : 0 ≤ k := h.lower _ transpose_one
  have hc' : 0 ≤ c := (mul_nonneg (by linarith [h.pos] : 0 ≤ l/2)
    (Certificate.norm_nonneg _)).trans ((loss_lower hx).trans hc)
  have b := mul_le_mul_of_nonneg_right ((penalty_growth (y := y) h hx).trans
    (show 4 * (loss V l y X + trace X) + 2*l*normSq y ≤ 4 * (c + trace X) + 2*l*normSq y by
      linarith)) hk
  have a := (trace_bound h hx).trans b
  change trace X ≤ 4*k + k*(4*c+2*l*normSq y)+1
  have hp : 0 ≤ k*(4*c+2*l*normSq y) :=
    mul_nonneg hk (add_nonneg (by positivity) (mul_nonneg (by linarith [h.pos]) (Certificate.norm_nonneg _)))
  by_contra! hp'
  have ht : 1 < trace X := by linarith
  have hb := mul_lt_mul_of_pos_left hp' (by linarith : 0 < trace X)
  linarith only [ht,hb,a,mul_le_mul_of_nonneg_right ht.le hp]

theorem sublevel_box (h : ConvexRange V l) (hx : X.PosDef) {c : ℝ}
    (hc : loss V l y X ≤ c) :
    X ∈ Metric.closedBall (0 : Form ι) (guardRadius V l y c) ∩
      ({D : Form ι | D.PosSemidef} ∩ {D : Form ι | exp (-c - Fintype.card ι) ≤ D.det}) := by
  refine ⟨?_,hx.posSemidef,?_⟩
  · have ht := trace_guard h hx hc
    have hn := hx.posSemidef.trace_nonneg
    rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff (hn.trans ht)]
    intro i j
    rw [Real.norm_eq_abs]
    exact (abs_le_of_sq_le_sq ((fro_entry X i j).trans (fro_trace hx)) hn).trans ht
  · apply (Real.le_log_iff_exp_le hx.det_pos).mp
    rw [loss] at hc
    linarith only [hc,base_nonneg hx,
      mul_nonneg (show 0 ≤ l/2 by linarith [h.pos]) (Certificate.norm_nonneg (values V X-y))]

omit [Fintype μ] [LinearOrder ι] in
theorem continuous_values (V : μ → Label ι) : Continuous (values V) := by
  unfold values energy pair
  fun_prop

theorem continuous_loss (V : μ → Label ι) (l : ℝ) (y : Vec μ) (hx : X.PosDef) :
    ContinuousAt (loss V l y) X := by
  have e : ContinuousAt (fun D : Form ι => log D.det) X :=
    (continuous_id.matrix_det.continuousAt).log hx.det_pos.ne'
  have c : Continuous (values V) := continuous_values V
  unfold loss B turn normSq
  fun_prop

theorem exists_fit (h : ConvexRange V l) (y : Vec μ) : ∃ X, Fits V l y X := by
  let c := loss V l y 1
  let K := Metric.closedBall (0 : Form ι) (guardRadius V l y c) ∩
      ({D : Form ι | D.PosSemidef} ∩ {D : Form ι | exp (-c - Fintype.card ι) ≤ D.det})
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_setOfPred_posSemidef.inter (isClosed_le continuous_const continuous_id.matrix_det))
  have hi : (1 : Form ι) ∈ K := sublevel_box h PosDef.one le_rfl
  have hp : ∀ X ∈ K, X.PosDef := fun X hx =>
    hx.2.1.posDef_iff_det_ne_zero.mpr ((Real.exp_pos _).trans_le hx.2.2).ne'
  obtain ⟨X,hx,hm⟩ := hc.exists_isMinOn ⟨1,hi⟩
    (f := loss V l y) (fun D hd => (continuous_loss V l y (hp _ hd)).continuousWithinAt)
  refine ⟨X,hp _ hx,fun D hd => ?_⟩
  rcases le_total (loss V l y D) c with hb|hb
  · exact hm (sublevel_box h hd hb)
  · exact (hm hi).trans hb

end NoisyTomography
