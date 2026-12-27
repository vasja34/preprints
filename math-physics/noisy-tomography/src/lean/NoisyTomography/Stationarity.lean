import NoisyTomography.Attainment

/-! The normal equation, proved by bounding a secant on both sides. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}


theorem inverse_continuous {α : Type} [DecidableEq α] [Fintype α] {A : Sq α}
    (ha : A.PosDef) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ ha.det_pos.ne'

theorem loss_expand (V : μ → Label ι) (l : ℝ) (y : Vec μ) (X Z : Form ι) (r : ℝ) :
    loss V l y (X+r • Z) - loss V l y X =
      r * (quadratic V l X Z - l * (y ⬝ᵥ values V Z)) +
      r^2 / 2 * quadratic V l Z Z + log X.det - log (X+r • Z).det := by
  simp only [loss,quadratic,B_expansion,values_add,norm_dot, sub_dotProduct,dotProduct_sub,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm (values V Z) (values V X), dotProduct_comm (values V Z) y]
  ring

theorem loss_gap (V : μ → Label ι) (l : ℝ) (y : Vec μ) (X D : Form ι) :
    loss V l y D - loss V l y X =
      quadratic V l X (D-X) - l * (y ⬝ᵥ values V (D-X)) +
      quadratic V l (D-X) (D-X) / 2 + log X.det - log D.det := by
  have e := loss_expand V l y X (D-X) 1
  rw [one_smul,add_sub_cancel,one_mul,one_pow] at e
  linarith

theorem stationary_fits (h : ConvexRange V l) (hx : Stationary V l y X) : Fits V l y X := by
  refine ⟨hx.1,fun D hd => ?_⟩
  have hs : (D-X)ᵀ = D-X := by rw [transpose_sub,symmetric hd,symmetric hx.1]
  apply sub_nonneg.mp
  rw [loss_gap,hx.2 _ hs]
  linarith only [h.lower _ hs,supporting hx.1 hd]

theorem Fits.support (hx : Fits V l y X) (hz : Zᵀ = Z) :
    trace (X⁻¹ * Z) ≤ quadratic V l X Z - l * (y ⬝ᵥ values V Z) := by
  let c := quadratic V l X Z - l * (y ⬝ᵥ values V Z)
  let w := fun r : ℝ => trace ((X+r • Z)⁻¹ * Z) - r / 2 * quadratic V l Z Z
  have cont : ContinuousAt (fun r : ℝ => (X+r • Z)⁻¹) 0 := by
    exact ContinuousAt.comp (f := fun r : ℝ => X+r • Z) (g := Inv.inv)
      (by simpa using inverse_continuous hx.1) (by fun_prop)
  have cw : ContinuousAt w 0 := by
    unfold w
    have : Continuous (fun M : Form ι => trace (M*Z)) := by fun_prop
    exact (this.continuousAt.comp cont).sub (by fun_prop)
  have limit : Tendsto w (𝓝[>] 0) (𝓝 (trace (X⁻¹ * Z))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [w] using cw.tendsto
  apply le_of_tendsto limit
  have hp := (small_move hx.1 hz).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [hp,self_mem_nhdsWithin] with r hr hr'
  have hrp : 0 < r := hr'
  have h := supporting hr hx.1
  rw [show X - (X+r • Z) = -(r • Z) by abel,Matrix.mul_neg,Matrix.mul_smul,trace_neg,
    trace_smul, smul_eq_mul] at h
  have a := sub_nonneg.mpr (hx.2 _ hr)
  rw [loss_expand] at a
  apply le_of_mul_le_mul_left _ hrp
  unfold w
  linarith only [a,h]

theorem Fits.stationary (hx : Fits V l y X) : Stationary V l y X := by
  refine ⟨hx.1,fun Z hz => le_antisymm ?_ (hx.support hz)⟩
  have a := hx.support (Z := (-1 : ℝ) • Z) (by rw [transpose_smul,hz])
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,quad_scale,read_scale,dotProduct_smul,
    smul_eq_mul] at a
  linarith

theorem pure_fit (h : ConvexRange V l) (hg : G ∈ model ι) :
    Fits V l (values V G) G := by
  apply stationary_fits h
  refine ⟨hg.1,fun Z _ => ?_⟩
  rw [quadratic,add_sub_cancel_right,B,turn_inv hg]

end NoisyTomography
