import NoisyTomography.Projection

/-! The explicit quadratic update followed by the exact log-determinant step. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}


def stepSize (V : μ → Label ι) (l : ℝ) := (1+l*cost V)⁻¹

def force (V : μ → Label ι) (l : ℝ) (y : Vec μ) (X : Form ι) :=
  turn X + l • syn V (values V X-y)

def iterateOnce (V : μ → Label ι) (l : ℝ) (y : Vec μ) (X : Form ι) :=
  spectralStep (stepSize V l) (X - stepSize V l • force V l y X)

omit [LinearOrder ι] in
theorem cost_nn (V : μ → Label ι) : 0 ≤ cost V :=
  Finset.sum_nonneg fun _ _ => fro_nonneg _

theorem step_pos (h : ConvexRange V l) : 0 < stepSize V l := by
  unfold stepSize
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg h.pos.le (cost_nn _)))

theorem step_pd (h : ConvexRange V l) (y : Vec μ) (X : Form ι) :
    (iterateOnce V l y X).PosDef := spectral_positive (step_pos h) _

theorem force_test (V : μ → Label ι) (l : ℝ) (y : Vec μ) (X D : Form ι) :
    trace (force V l y X * D) = quadratic V l X D - l * (y ⬝ᵥ values V D) := by
  have b := B_syn (turn D) V (values V X-y)
  rw [turn_twice,B,turn_twice,trace_mul_comm] at b
  rw [force,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,b,smul_eq_mul,
    sub_dotProduct,quadratic,B]
  ring

theorem force_symm (V : μ → Label ι) (l : ℝ) (y : Vec μ) (hx : Xᵀ = X) :
    (force V l y X)ᵀ = force V l y X := by
  rw [force,transpose_add,transpose_smul,syn_symm,turn_symm hx]

theorem quad_major (h : ConvexRange V l) (hx : Xᵀ = X) :
    stepSize V l * quadratic V l X X ≤ froSq X := by
  have hb := trace_cauchy (turn X) X
  rw [fro_turn hx,← sq] at hb
  have he : B X X ≤ froSq X := le_of_sq_le_sq hb (fro_nonneg X)
  rw [stepSize,inv_mul_le_iff₀ (show 0 < 1+l*cost V from
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg h.pos.le (cost_nn _))),
    quadratic,← norm_dot]
  linarith only [he,mul_le_mul_of_nonneg_left (measurement_cost V X) h.pos.le]

theorem cross_bound (h : ConvexRange V l) (hx : Xᵀ = X) (hy : Yᵀ = Y) :
    2 * (trace (X*Y) - stepSize V l * quadratic V l X Y) ≤ froSq X + froSq Y := by
  have hs : (X-Y)ᵀ = X-Y := by rw [transpose_sub,hx,hy]
  have a := quad_major h hs
  rw [quad_sub,quad_comm _ _ _ X,quad_comm _ _ _ Y,quad_sub,quad_sub,quad_comm _ _ Y X,
    froSq,hs,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub,
    trace_mul_comm Y X] at a
  rw [froSq,froSq,hx,hy]
  linarith only [a,mul_nonneg (step_pos h).le (h.lower X hx),
    mul_nonneg (step_pos h).le (h.lower Y hy)]

theorem force_stationary (hx : Fits V l y X) : force V l y X = X⁻¹ := by
  have hs : (force V l y X-X⁻¹)ᵀ = force V l y X-X⁻¹ := by
    rw [transpose_sub, force_symm V l y (symmetric hx.1),symmetric hx.1.inv]
  apply sub_eq_zero.mp
  apply fro_eq.mp
  rw [froSq,hs,Matrix.sub_mul,trace_sub,force_test,hx.stationary.2 _ hs,sub_self]

theorem step_decay (h : ConvexRange V l) (hx : Fits V l y X) (hz : Zᵀ = Z) :
    let D := iterateOnce V l y Z
    froSq (D-X) + 2*stepSize V l * gap D X ≤ froSq (Z-X) := by
  let D := iterateOnce V l y Z
  have hd : D.PosDef := step_pd h y Z
  have hs : (D-X)ᵀ = D-X := by rw [transpose_sub,symmetric hd,symmetric hx.1]
  have e : D - stepSize V l • D⁻¹ = Z - stepSize V l • force V l y Z :=
    spectral_equation (step_pos h)
      (by rw [transpose_sub,transpose_smul,hz,force_symm V l y hz])
  have f : D-X + stepSize V l • (X⁻¹-D⁻¹) =
      Z-X - stepSize V l • (force V l y Z - force V l y X) := by
    rw [force_stationary hx,smul_sub,smul_sub]
    have a : D = Z - stepSize V l • force V l y Z + stepSize V l • D⁻¹ :=
      sub_eq_iff_eq_add.mp e
    rw [show D-X = (Z - stepSize V l • force V l y Z + stepSize V l • D⁻¹)-X by
      exact congrArg (·-X) a]
    abel
  have a := congrArg (fun U => trace (U*(D-X))) f
  rw [Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,← gap,
    Matrix.sub_mul (Z-X) _,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,
    Matrix.sub_mul (force V l y Z),trace_sub,force_test,force_test,sub_sub_sub_cancel_right] at a
  have b := cross_bound h (show (Z-X)ᵀ = Z-X by rw [transpose_sub,hz,symmetric hx.1]) hs
  have q : quadratic V l (Z-X) (D-X) = quadratic V l Z (D-X) - quadratic V l X (D-X) := by
    rw [quad_comm,quad_sub,quad_comm _ _ _ Z,quad_comm _ _ _ X]
  have de : froSq (D-X) = trace ((D-X)*(D-X)) := by rw [froSq,hs]
  rw [q,de] at b
  change froSq (D-X) + 2*stepSize V l * gap D X ≤ froSq (Z-X)
  rw [froSq,hs]
  linarith only [a,b]

end NoisyTomography
