import SymplecticTomography.Units

/-! Elementary Euclidean bounds used in the inverse estimate. -/
noncomputable section
open Matrix Real

namespace SymplecticTomography.Certificate

variable {α μ ι : Type} [Fintype α] [Fintype μ] [Fintype ι]

def normSq (v : Vec μ) := ∑ i, v i ^ 2

theorem norm_nonneg (v : Vec μ) : 0 ≤ normSq v := by unfold normSq; positivity

theorem dot_bound (s t : Vec μ) : (s ⬝ᵥ t)^2 ≤ normSq s * normSq t :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s t

theorem bilinear_bound (H : Sq μ) (v : Vec μ) {b : ℝ}
    (hb : 0 ≤ b) (hw : froSq H ≤ b^2) : -(pair H v v) ≤ b * normSq v := by
  have hv := norm_nonneg v
  have hy : normSq (H *ᵥ v) ≤ b^2 * normSq v := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hw hv)
    rw [fro_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => dot_bound (H i) v
  have hz := (dot_bound v (H *ᵥ v)).trans (mul_le_mul_of_nonneg_left hy hv)
  rw [pair]
  nlinarith only [hz, mul_nonneg hb hv]

theorem fro_triangle (X Y : Sq α) :
    √(froSq (X + Y)) ≤ √(froSq X) + √(froSq Y) := by
  have h := dot_bound (fun p : α × α => X p.1 p.2) (fun p => Y p.1 p.2)
  simp only [normSq,dotProduct,Fintype.sum_prod_type,← fro_sum] at h
  have hs : ∑ i, ∑ j, X i j * Y i j ≤ √(froSq X) * √(froSq Y) := by
    rw [← sqrt_mul (fro_nonneg _)]
    exact (le_abs_self _).trans (abs_le_sqrt h)
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have he : froSq (X+Y) =
      froSq X + 2 * (∑ i, ∑ j, X i j * Y i j) + froSq Y := by
    simp only [fro_sum, Matrix.add_apply,add_sq, Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [he,add_sq,sq_sqrt (fro_nonneg _),sq_sqrt (fro_nonneg _)]
  linarith

variable [LinearOrder ι]

theorem syn_fro (V : μ → Label ι) (t : Vec μ) : froSq (syn V t) = pair (N V) t t := by
  classical
  rw [froSq, syn_symm]
  have h := B_syn (turn (syn V t)) V t
  rw [B,turn_twice,values_N] at h
  exact h

theorem correction_trace (V : μ → Label ι) {H : Sq μ} (hs : Hᵀ = H) :
    ∑ i, froSq (syn V (H.col i)) = trace (H * N V * H) := by
  classical
  rw [trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [syn_fro,diag_apply,← pair_axis (H * N V * H) i i, pair,pair, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (axis i), ← mulVec_transpose,hs,axis,mulVec_single_one]

omit [Fintype ι] [LinearOrder ι] in
theorem syn_linear (V : μ → Label ι) (H : Sq μ) (y : Vec μ) :
    syn V (H *ᵥ y) = ∑ i, y i • syn V (H.col i) := by
  unfold syn
  simp only [Matrix.mulVec,dotProduct, Finset.sum_smul, Finset.smul_sum,smul_smul, col_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem correction_bound (V : μ → Label ι) {H : Sq μ} (hs : Hᵀ = H) (y : Vec μ) :
    froSq (syn V (H *ᵥ y)) ≤ trace (H * N V * H) * normSq y := by
  rw [← correction_trace _ hs, syn_linear, fro_sum]
  simp only [fro_sum, Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm (f := fun i a => ∑ b, (syn V (H.col i) a b)^2), Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_comm]
  exact dot_bound y (fun i => syn V (H.col i) a b)

end SymplecticTomography.Certificate
