import NoisyTomography.Stationarity

/-! Monotonicity of the inverse barrier and the extra surplus at a pure endpoint. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}

variable {α : Type} [Fintype α] [DecidableEq α] {A C : Sq α}

def gap (A C : Sq α) := trace ((C⁻¹ - A⁻¹) * (A-C))

theorem gap_trace (ha : A.PosDef) (hc : C.PosDef) :
    gap A C = trace (C⁻¹*A) + trace (A⁻¹*C) - 2 * Fintype.card α := by
  rw [gap,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,nonsing_inv_mul A (det_unit ha),
    nonsing_inv_mul C (det_unit hc),trace_sub,trace_sub,trace_sub,trace_one]
  ring

theorem gap_product (ha : A.PosDef) (hc : C.PosDef) :
    gap A C = trace (A⁻¹ * (A-C) * C⁻¹ * (A-C)) := by
  rw [gap,Matrix.mul_sub A⁻¹ A C,Matrix.sub_mul (A⁻¹*A), nonsing_inv_mul A (det_unit ha),
    one_mul,Matrix.mul_assoc A⁻¹ C C⁻¹,mul_nonsing_inv C (det_unit hc),Matrix.mul_one]

theorem gap_pos (ha : A.PosDef) (hc : C.PosDef) (hne : A ≠ C) : 0 < gap A C := by
  rw [gap_product ha hc]
  exact strict_trace ha.inv hc.inv (by rw [transpose_sub,symmetric ha,symmetric hc])
    (sub_ne_zero.mpr hne)

theorem gap_nonneg (ha : A.PosDef) (hc : C.PosDef) : 0 ≤ gap A C := by
  by_cases e : A = C
  · simp [gap,e]
  exact (gap_pos ha hc e).le

theorem Fits.secant (hx : Fits V l y X) (hd : Fits V l z Y) :
    quadratic V l (X-Y) (X-Y) + gap X Y =
      l * ((y-z) ⬝ᵥ values V (X-Y)) := by
  have hs : (X-Y)ᵀ = X-Y := by rw [transpose_sub,symmetric hx.1,symmetric hd.1]
  have eq : quadratic V l (X-Y) (X-Y) = quadratic V l X (X-Y)-quadratic V l Y (X-Y) := by
    rw [quad_sub V l (X-Y),quad_comm _ _ X (X-Y),quad_comm _ _ Y (X-Y)]
  rw [eq, gap, Matrix.sub_mul,trace_sub, sub_dotProduct]
  linarith only [hx.stationary.2 _ hs, hd.stationary.2 _ hs]

theorem unique_fit (h : ConvexRange V l) (hx : Fits V l y X) (hy : Fits V l y Y) : X = Y := by
  by_contra hn
  have b := hx.secant hy
  rw [sub_self,zero_dotProduct,mul_zero] at b
  exact (add_pos_of_nonneg_of_pos
    (h.lower (X-Y) (by rw [transpose_sub,symmetric hx.1,symmetric hy.1]))
    (gap_pos hx.1 hy.1 hn)).ne' b

theorem well_posed (h : Sharp V γ) (hl : γ ≤ l) (y : Vec μ) :
    ∃! X, Fits V l y X := by
  obtain ⟨X,hx⟩ := exists_fit (h.admissible hl) y
  exact ⟨X,hx,fun _ hy => unique_fit (h.admissible hl) hy hx⟩

theorem pure_surplus (hx : X.PosDef) (hg : G ∈ model ι) :
    0 ≤ B (X-G) (X-G) + 2 * gap X G := by
  have b := product_support hx.inv hg.1
  rw [determinant hg,Real.log_one, det_nonsing_inv,Ring.inverse_eq_inv, Real.log_inv] at b
  have a := product_support (rotate_pd hx) hx
  rw [rotate_det] at a
  have bg : B G G = Fintype.card (Phase ι) := by
    rw [B,turn_inv hg,nonsing_inv_mul _ (det_unit hg.1),trace_one]
  have e : B G X = trace (G⁻¹*X) := by rw [B,turn_inv hg]
  rw [gap_trace hx hg.1,B_sub,B_comm _ X,B_sub,B_comm X G,B_comm (X-G) G,B_sub,bg,e,B]
  linarith only [a,b]

theorem Fits.anchored (hx : Fits V l y X) (h : ConvexRange V l) (hg : G ∈ model ι) :
    quadratic V (2*l) (X-G) (X-G) ≤ 2*l * ((y-values V G) ⬝ᵥ values V (X-G)) := by
  have b := hx.secant (pure_fit h hg)
  unfold quadratic at *
  linarith only [b,pure_surplus hx.1 hg]

end NoisyTomography
