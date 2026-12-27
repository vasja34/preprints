import SymplecticTomography.Residual

/-! Symmetrized coordinate tests. Their diagonal sum gives the exact
trace factor in the stability estimate. -/
noncomputable section
open Matrix Set

namespace SymplecticTomography.Certificate

variable {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ] [LinearOrder ι]
  {V : μ → Label ι} {T : Matrix κ μ ℝ} {H : Sq μ} {X : Form ι}

def unitTest (i j : Phase ι) : Form ι :=
  (1/2 : ℝ) • (vecMulVec (axis i) (axis j) + vecMulVec (axis j) (axis i))

def products (V : μ → Label ι) (i j : Phase ι) : Vec μ := fun k => V k i * V k j

omit [Fintype ι] in
theorem unit_symm (i j : Phase ι) : (unitTest i j)ᵀ = unitTest i j := by
  rw [unitTest,transpose_smul,transpose_add,transpose_vecMulVec,transpose_vecMulVec,add_comm]

theorem unit_trace (hx : Xᵀ = X) (i j : Phase ι) :
    trace (X * unitTest i j) = X i j := by
  have he (i j : Phase ι) :
      trace (X * vecMulVec (axis i) (axis j)) = X j i := by
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    exact pair_axis X j i
  rw [unitTest,Matrix.mul_smul,Matrix.mul_add,trace_smul,trace_add,he,he,smul_eq_mul,
    show X j i = X i j from congrArg (fun A : Form ι => A i j) hx]
  ring

omit [Fintype μ] in
theorem values_unit (V : μ → Label ι) (i j : Phase ι) :
    values V (unitTest i j) = products V i j := by
  ext k
  have h : energy (V k) (unitTest i j) = trace (outer (V k) * unitTest i j) := by
    rw [trace_mul_comm,outer,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]; rfl
  rw [values, h, unit_trace (by rw [outer,transpose_vecMulVec])]
  rfl

theorem unit_B (i j : Phase ι) :
    B (unitTest i j) (unitTest i j) = -(J ι ℝ i j ^ 2) / 2 := by
  have h (a b : Phase ι) : J ι ℝ b a = -J ι ℝ a b :=
    congrArg (fun A : Form ι => A a b) (J_transpose ι ℝ)
  have hz (a : Phase ι) : J ι ℝ a a = 0 := by linarith [h a a]
  have ht (a b : Phase ι) :
      ((J ι ℝ)ᵀ * vecMulVec (axis a) (axis b) * J ι ℝ) i j = J ι ℝ a i * J ι ℝ b j := by
    rw [mul_vecMulVec,vecMulVec_mul,vecMulVec_apply,mulVec_transpose]
    simp [axis]
  rw [B,unit_trace (turn_symm (unit_symm i j)),turn,unitTest,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,ht,ht,
    hz,hz,h i j]
  ring

theorem units_sum : ∑ i : Phase ι, ∑ j, B (unitTest i j) (unitTest i j) =
    -(Fintype.card ι : ℝ) := by
  have hf : froSq (J ι ℝ) = 2 * (Fintype.card ι : ℝ) := by
    rw [froSq, J_transpose,Matrix.neg_mul,J_squared,neg_neg,trace_one,Fintype.card_sum]
    push_cast; ring
  rw [fro_sum] at hf
  simp only [unit_B, ← Finset.sum_div, Finset.sum_neg_distrib, hf]
  ring

theorem residual_entry (hx : Xᵀ = X) (hs : Hᵀ = H) (V : μ → Label ι) (i j : Phase ι) :
    residualForm V H X (unitTest i j) = (turn X - correction V H X) i j := by
  rw [residualForm,B,unit_trace (turn_symm hx),values_unit,pair_comm hs,Matrix.sub_apply,
    pair,correction,syn,Matrix.sum_apply]
  simp only [outer,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  rw [dotProduct_comm]; rfl

omit [LinearOrder ι] [Fintype μ] in
theorem products_dot (V : μ → Label ι) (k l : μ) :
    ∑ i, ∑ j, products V i j k * products V i j l = N V k l := by
  simp only [products, N, of_apply, sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

omit [LinearOrder ι] in
theorem products_sum (V : μ → Label ι) (H : Sq μ) :
    ∑ i, ∑ j, pair H (products V i j) (products V i j) = trace (H * N V) := by
  have h (i j) : pair H (products V i j) (products V i j) =
      ∑ k, ∑ l, H k l * (products V i j l * products V i j k) := by
    simp only [pair,dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intros
    ring
  simp only [h, trace,diag_apply,Matrix.mul_apply,← products_dot,
    Finset.mul_sum]
  simp only [Finset.sum_comm (β := ℝ) (α := Phase ι) (γ := μ)]

def rho (V : μ → Label ι) (H : Sq μ) := -(Fintype.card ι : ℝ) - trace (H * N V)

theorem residual_trace (V : μ → Label ι) (H : Sq μ) :
    ∑ i, ∑ j, residualForm V H (unitTest i j) (unitTest i j) = rho V H := by
  simp only [residualForm,values_unit,Finset.sum_sub_distrib,units_sum,products_sum,rho]

end SymplecticTomography.Certificate
