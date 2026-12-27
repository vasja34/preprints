import NoisyTomography.Iteration

/-! Certify an independent solver by its residual. Quantify the size of a data ball. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}


def errorSq (V : μ → Label ι) (l : ℝ) (y : Vec μ) (D : Form ι) :=
  radiusSq V l y * (trace D)^2 * froSq (force V l y D-D⁻¹)

theorem residual_pair (hx : Fits V l y X) (D : Form ι) :
    trace ((force V l y D-D⁻¹)*(D-X)) = quadratic V l (D-X) (D-X) + gap D X := by
  have e : quadratic V l (D-X) (D-X) = quadratic V l D (D-X) - quadratic V l X (D-X) := by
    rw [quad_sub V l (D-X),quad_comm _ _ D (D-X),quad_comm _ _ X (D-X)]
  rw [e,gap,Matrix.sub_mul,Matrix.sub_mul,trace_sub,trace_sub,← force_stationary hx,force_test,force_test]
  ring

theorem Fits.residual (hx : Fits V l y X) (h : ConvexRange V l) (hd : Y.PosDef) :
    froSq (Y-X) ≤ errorSq V l y Y := by
  have p := gap_nonneg hd hx.1
  have q := h.lower (Y-X) (by rw [transpose_sub,symmetric hd,symmetric hx.1])
  have c := trace_cauchy (force V l y Y - Y⁻¹) (Y-X)
  rw [residual_pair hx] at c
  have t := (pow_le_pow_left₀ p (le_add_of_nonneg_left q) 2).trans c
  have b := pow_le_pow_left₀ (fro_nonneg _) (gap_lower hd hx.1) 2
  rw [mul_pow,mul_pow] at b
  have j := b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hx.trace_control h) (sq_nonneg _)) (sq_nonneg _))
  have u := j.trans (mul_le_mul_of_nonneg_left t (mul_nonneg (sq_nonneg _) (radius_nn h y)))
  rcases (fro_nonneg (Y-X)).eq_or_lt with e|e
  · rw [←e,errorSq]
    exact mul_nonneg (mul_nonneg (radius_nn h y) (sq_nonneg _)) (fro_nonneg _)
  apply le_of_mul_le_mul_right _ e
  unfold errorSq radiusSq
  linarith only [u]

theorem Fits.ball_gain (hx : Fits V l y X) (hd : Fits V l z Y) (h : ConvexRange V l)
    {r : ℝ} (hr : 1 ≤ r) (hy : size y ≤ r) (hz : size z ≤ r) :
    size (values V X-values V Y) ≤
      l * cost V * ((2*dim ι+l)*quadratic V l 1 1) * r^2 * size (y-z) := by
  have b {w : Vec μ} {D : Form ι} (hw : Fits V l w D) (hs : size w ≤ r) :
      trace D ^ 2 ≤ (2*dim ι+l)*quadratic V l 1 1*r^2 := by
    apply (hw.trace_control h).trans
    rw [mul_right_comm (2*dim ι+l)]
    apply mul_le_mul_of_nonneg_right _ (h.lower _ transpose_one)
    have a := pow_le_pow_left₀ (size_nn _) hs 2
    rw [size_sq] at a
    linarith only [mul_le_mul_of_nonneg_left a h.pos.le,
      mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ r^2 by nlinarith) (dim_nn ι)]
  apply (hx.local_gain hd h).trans
  apply mul_le_mul_of_nonneg_right _ (size_nn _)
  rw [mul_assoc (l * cost V)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.pos.le (cost_nn V))
  nlinarith only [b hx hy,b hd hz,sq_nonneg (trace X-trace Y)]

end NoisyTomography
