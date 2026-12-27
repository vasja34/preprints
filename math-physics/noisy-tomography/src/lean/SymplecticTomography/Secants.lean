import SymplecticTomography.Frames

/-! The symplectic involution separates a secant from a positive kernel. -/
noncomputable section
open Matrix Set

namespace SymplecticTomography.Certificate

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]

def froSq (X : Sq α) := trace (Xᵀ * X)

theorem fro_sum (X : Sq α) : froSq X = ∑ i, ∑ j, (X i j) ^ 2 := by
  unfold froSq
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

theorem fro_nonneg (X : Sq α) : 0 ≤ froSq X := by
  rw [fro_sum]
  positivity

theorem fro_eq {X : Sq α} : froSq X = 0 ↔ X = 0 := by
  rw [froSq, ← conjTranspose_eq_transpose_of_trivial, trace_conjTranspose_mul_self_eq_zero_iff]

def turn (X : Form ι) := (J ι ℝ)ᵀ * X * J ι ℝ
def B (X Y : Form ι) := trace (turn X * Y)

theorem turn_inv {G : Form ι} (hg : G ∈ model ι) : turn G = G⁻¹ := by
  rw [turn, J_transpose, SymplecticGroup.inv_eq_symplectic_inv _ hg.2, symmetric hg.1]

theorem turn_symm {X : Form ι} (hx : Xᵀ = X) : (turn X)ᵀ = turn X := by
  rw [turn, transpose_mul, transpose_mul, hx, transpose_transpose, Matrix.mul_assoc]

theorem turn_twice (X : Form ι) : turn (turn X) = X := by
  simp only [turn, J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    ← Matrix.mul_assoc, J_squared, Matrix.one_mul]
  rw [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, neg_neg]

theorem B_comm (X Y : Form ι) : B X Y = B Y X := by
  rw [B, B, turn, turn, J_transpose, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.trace_neg, Matrix.trace_neg, Matrix.mul_assoc _ (J ι ℝ) Y, trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem B_add (X Y Z : Form ι) : B X (Y + Z) = B X Y + B X Z := by
  rw [B, Matrix.mul_add, trace_add]; rfl

theorem B_sub (X Y Z : Form ι) : B X (Y - Z) = B X Y - B X Z := by
  rw [B, Matrix.mul_sub, trace_sub]; rfl

theorem B_smul (X Y : Form ι) (t : ℝ) : B X (t • Y) = t * B X Y := by
  rw [B, Matrix.mul_smul, trace_smul]; rfl

theorem B_self_turn (X : Form ι) : B (turn X) (turn X) = B X X := by
  rw [B, turn_twice, trace_mul_comm]; rfl

theorem fro_turn {X : Form ι} (hx : Xᵀ = X) : froSq (turn X) = froSq X := by
  rw [froSq, turn_symm hx, froSq, hx, ← B, B_comm, B, turn_twice]

theorem strict_trace {A D C : Sq α} [DecidableEq α] (ha : A.PosDef) (hc : C.PosDef)
    (hd : Dᵀ = D) (hn : D ≠ 0) : 0 < trace (A * D * C * D) := by
  obtain ⟨P,hp,rfl⟩ := gram_factor ha
  obtain ⟨Q,hq,rfl⟩ := gram_factor hc
  have hqt : IsUnit Qᵀ :=
    (isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp hq)
  have he : P * D * Qᵀ ≠ 0 := by
    intro hz
    apply hn
    apply hp.mul_left_cancel
    apply hqt.mul_right_cancel
    simp only [hz,Matrix.mul_zero,Matrix.zero_mul]
  have ht : 0 < froSq (P * D * Qᵀ) := lt_of_le_of_ne (fro_nonneg _) (Ne.symm (mt fro_eq.mp he))
  rw [froSq, transpose_mul, transpose_mul, hd, transpose_transpose,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle] at ht
  simp only [← Matrix.mul_assoc] at ht
  rw [Matrix.mul_assoc _ P D, Matrix.mul_assoc _ Pᵀ (P * D), trace_mul_comm] at ht
  simpa only [Matrix.mul_assoc] using ht

theorem secant {G H : Form ι} (hg : G ∈ model ι) (hh : H ∈ model ι) (hne : G ≠ H) :
    B (G-H) (G-H) < 0 := by
  have hd : (G-H)ᵀ = G-H := by rw [transpose_sub, symmetric hg.1, symmetric hh.1]
  have he : turn (G-H) = -(G⁻¹ * (G-H) * H⁻¹) := by
    rw [show turn (G-H) = turn G - turn H by simp only [turn,Matrix.mul_sub,Matrix.sub_mul],
      turn_inv hg, turn_inv hh, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ (det_unit hg.1),
      Matrix.one_mul, mul_nonsing_inv_cancel_right _ _ (det_unit hh.1), neg_sub]
  rw [B, he, Matrix.neg_mul, trace_neg, neg_lt_zero]
  exact strict_trace hg.1.inv hh.1.inv hd (sub_ne_zero.mpr hne)

end SymplecticTomography.Certificate
