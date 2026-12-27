import NoisyTomography.Bench

/-! At the critical value the entire fit reduces to a scalar comparison. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

namespace Bench

def moment (X : Form OneMode) := X rowX rowX + X rowY rowY + X rowX rowY

def pencil (y : Three) (t : ℝ) : Form OneMode := force list 1 y (two t 0)

def cap (y : Three) : ℝ := 1 + max 0 (max (y 0) (max (y 1) (y 2)))

variable {t s : ℝ} {X : Form OneMode} {y : Three}

theorem exact_pencil (hx : Xᵀ = X) (y : Three) :
    force list 1 y X = pencil y (moment X) := by
  have h : X rowY rowX = X rowX rowY := congrArg (fun Z : Form OneMode => Z rowX rowY) hx
  rw [pencil,gradient,force,readings,h]
  unfold rowX rowY at *
  ext i j
  rcases i with (i|i) <;> rcases j with (j|j) <;> fin_cases i <;> fin_cases j <;>
    simp [moment,syn,outer,vecMulVec,list,axis,rowX,rowY,turn,Matrix.J,Matrix.mul_apply,
      OneMode,Fintype.sum_sum_type,Fin.sum_univ_three,h] <;> ring

theorem at_root (hx : Fits list 1 y X) : pencil y (moment X) = X⁻¹ := by
  rw [← exact_pencil (symmetric hx.1), force_stationary hx]

theorem moment_trace (hx : Xᵀ = X) (y : Three) (s t : ℝ) :
    trace ((pencil y t - pencil y s)*X) = 2*(t-s)*moment X := by
  have h : X rowY rowX = X rowX rowY := congrArg (fun Z : Form OneMode => Z rowX rowY) hx
  unfold rowX rowY at *
  simp [pencil,gradient,trace,Matrix.mul_apply,Fintype.sum_sum_type,OneMode,h,moment,rowX,rowY]
  ring

theorem pencil_rises (y : Three) (hst : s ≤ t) (hp : (pencil y s).PosDef) :
    (pencil y t).PosDef := by
  by_cases h : s = t
  · rwa [← h]
  have pd : (pencil y t-pencil y s).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr ?_,?_⟩
    · unfold Matrix.IsSymm pencil
      rw [transpose_sub,force_symm _ _ _ (X := two t 0) (diagonal_transpose _),
        force_symm _ _ _ (X := two s 0) (diagonal_transpose _)]
    intro v hv
    have p : 0 < v rowX ^ 2 + v rowY ^ 2 := by
      by_contra! hc
      have u : v rowX = 0 := by nlinarith [sq_nonneg (v rowY)]
      have w : v rowY = 0 := by nlinarith [sq_nonneg (v rowX)]
      apply hv
      funext i
      rcases i with (i|i) <;> fin_cases i
      · exact u
      · exact w
    have cp := mul_pos (lt_of_le_of_ne hst h |> sub_pos.mpr)
      (add_pos_of_pos_of_nonneg p (sq_nonneg (v rowX + v rowY)))
    unfold rowX rowY at cp
    simp [pencil,gradient,dotProduct,mulVec,Fintype.sum_sum_type,OneMode]
    linarith only [cp]
  simpa using pd.add hp

theorem sum_read (hx : Xᵀ = X) : ∑ i, values list X i = 2*moment X := by
  have h : X rowY rowX = X rowX rowY := congrArg (fun Z : Form OneMode => Z rowX rowY) hx
  simp [readings,Fin.sum_univ_three,h,moment]
  ring

theorem trace_le (hx : X.PosDef) : trace X ≤ 2*moment X := by
  rw [← sum_read (symmetric hx),Fin.sum_univ_three]
  have e : values list X 0 + values list X 1 = trace X := by
    simp [readings,trace,Fintype.sum_sum_type,rowX,rowY,OneMode]
  rw [e]
  exact le_add_of_nonneg_right (pair_nonneg hx _)

theorem moment_pos (hx : X.PosDef) : 0 < moment X := by
  have e := trace_le hx
  have p : 0 < trace X := by
    simp [trace,Fintype.sum_sum_type,OneMode]
    exact add_pos hx.diag_pos hx.diag_pos
  linarith

theorem start_cap (hx : Fits list 1 y X) : moment X ≤ cap y := by
  have h := hx.stationary.2 _ (symmetric hx.1)
  rw [threshold_square (symmetric hx.1),nonsing_inv_mul X (det_unit hx.1),trace_one] at h
  change 2*moment X^2 - 1*(y ⬝ᵥ values list X) = _ at h
  simp only [Phase,OneMode,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
  have b (i : Fin 3) : y i ≤ cap y - 1 := by
    rw [cap,add_sub_cancel_left]
    fin_cases i <;> simp only [Fin.reduceFinMk] <;> solve_by_elim [le_max_of_le_left,
      le_max_of_le_right,le_max_left,le_max_right]
  have d : y ⬝ᵥ values list X ≤ (cap y - 1) * (2*moment X) := by
    rw [← sum_read (symmetric hx.1),Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (b i) (pair_nonneg hx.1 _)
  have u : 1 ≤ cap y := by unfold cap; exact le_add_of_nonneg_right (le_max_left _ _)
  by_contra! hc
  nlinarith only [h,d,hc,u,mul_pos (show 0 < moment X by linarith) (sub_pos.mpr hc)]

end Bench
end NoisyTomography
