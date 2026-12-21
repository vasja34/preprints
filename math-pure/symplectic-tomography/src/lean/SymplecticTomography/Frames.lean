import SymplecticTomography.Sums

/-! Realization in one marked Euclidean space. There is no assumption that
an arbitrary geometric source realizes the entire model. -/
noncomputable section
open Matrix Set

namespace SymplecticTomography

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem gram_factor {α : Type} [DecidableEq α] [Fintype α] {A : Sq α}
    (ha : A.PosDef) : ∃ R : Sq α, IsUnit R ∧ A = Rᵀ * R := by
  obtain ⟨R, hR, he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp ha.isStrictlyPositive
  exact ⟨R, hR, by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using he⟩

variable {ι : Type} [DecidableEq ι] [Fintype ι]

abbrev Frame (ι : Type) [DecidableEq ι] [Fintype ι] := symplecticGroup ι ℝ

def gram (T : Frame ι) := (T.val)ᵀ * T.val

theorem frame_iff {T : Form ι} :
    T ∈ symplecticGroup ι ℝ ↔ Tᵀ * J ι ℝ * T = J ι ℝ := by
  rw [← SymplecticGroup.transpose_mem_iff, SymplecticGroup.mem_iff, transpose_transpose]

theorem gram_mem (T : Frame ι) : gram T ∈ model ι := by
  simpa only [gram, Matrix.mul_one] using congruence model_one T.property

theorem determinant {G : Form ι} (hg : G ∈ model ι) : G.det = 1 :=
  SymplecticGroup.det_eq_one hg.2

theorem gram_energy (T : Frame ι) (v : Label ι) :
    energy v (gram T) = (T.val *ᵥ v) ⬝ᵥ (T.val *ᵥ v) := by
  rw [gram, energy, pair, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem gram_pair (T : Frame ι) (v w : Label ι) :
    pair (gram T) v w = (T.val *ᵥ v) ⬝ᵥ (T.val *ᵥ w) := by
  rw [gram, pair, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem realize {G : Form ι} (hg : G ∈ model ι) : ∃ T : Frame ι, gram T = G := by
  obtain ⟨hs, hd⟩ := decompose hg
  obtain ⟨R, hr, he⟩ := gram_factor (leading_pos hg)
  let S := shear G
  let T := fromBlocks R (R * S) 0 Rᵀ⁻¹
  have hu := (isUnit_iff_isUnit_det _).mp hr
  have hut : IsUnit Rᵀ.det := by rw [det_transpose]; exact hu
  have hS : Sᵀ = S := hs
  have ht : T ∈ symplecticGroup ι ℝ := by
    rw [SymplecticGroup.mem_iff, show T = _ from rfl, J, fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_one, zero_add, add_zero, transpose_zero, transpose_nonsing_inv,
      transpose_transpose, transpose_mul, hS, Matrix.mul_nonsing_inv R hu,
      Matrix.nonsing_inv_mul Rᵀ hut, Matrix.mul_assoc]
    simp
  refine ⟨⟨T,ht⟩, ?_⟩
  change Tᵀ * T = G
  refine Eq.trans ?_ hd
  change Tᵀ * T = assemble G.toBlocks₁₁ S
  unfold T
  rw [assemble, fromBlocks_transpose, fromBlocks_multiply, he, Matrix.mul_inv_rev]
  simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    transpose_nonsing_inv, transpose_transpose, transpose_mul, hS, Matrix.mul_assoc, add_comm]

theorem gram_range : range (gram (ι := ι)) = model ι :=
  Set.ext fun _ => ⟨by rintro ⟨T, rfl⟩; exact gram_mem T, realize⟩

theorem gram_iff (T U : Frame ι) :
    gram T = gram U ↔ ∃ K : Frame ι, gram K = 1 ∧ U = K * T := by
  constructor
  · intro he
    refine ⟨U * T⁻¹, ?_, by group⟩
    have hc : T.val * (T⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel T)
    change (U.val * (T⁻¹).val)ᵀ * (U.val * (T⁻¹).val) = 1
    unfold gram at he
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᵀ, ← he,
      Matrix.mul_assoc T.valᵀ, hc, Matrix.mul_one, ← transpose_mul, hc, transpose_one]
  · rintro ⟨K, hk, rfl⟩
    change T.valᵀ * T.val = (K.val * T.val)ᵀ * (K.val * T.val)
    unfold gram at hk
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K.valᵀ, hk, Matrix.one_mul]

end SymplecticTomography
