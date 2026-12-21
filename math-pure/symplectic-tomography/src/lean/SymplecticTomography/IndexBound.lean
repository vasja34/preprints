import SymplecticTomography.Stability

/-! The dimension count as a separate statement and the estimate
with no symmetry hypothesis on the inverse supplied by the caller. -/
noncomputable section
open Matrix Module Real

namespace SymplecticTomography.Certificate
variable {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ] [LinearOrder ι]

theorem negative_dimension (S : Submodule ℝ (Form ι))
    (hs : ∀ X ∈ S, Xᵀ = X) (hn : ∀ X ∈ S, X ≠ 0 → B X X < 0) :
    finrank ℝ S ≤ budget ι := by
  have h : Function.Injective (projection.comp S.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨X,hx⟩ hz
    suffices X = 0 by exact Subtype.ext this
    by_contra he
    apply (hn _ hx he).not_ge
    rw [B,minus_kernel (hs _ hx) hz]
    simpa only [froSq,hs _ hx] using fro_nonneg X
  have he := LinearMap.finrank_le_finrank_of_injective h
  rwa [finrank_prod, finrank_pi, ← two_mul, up_card] at he

omit [Fintype μ] in
theorem M_symm (V : μ → Label ι) : (M V)ᵀ = M V := by
  ext a b
  have hs : pair (J ι ℝ) (V b) (V a) = -pair (J ι ℝ) (V a) (V b) := by
    rw [pair, dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec,
      neg_dotProduct, dotProduct_comm, pair]
  simp [M,hs]

theorem residual_symm (V : μ → Label ι) (H : Sq μ) (hs : Hᵀ = H) (X Y : Form ι) :
    residualForm V H X Y = residualForm V H Y X := by
  rw [residualForm,residualForm,B_comm,pair_comm hs]

theorem stable_of_invertible [DecidableEq μ] {V : μ → Label ι} {D : Matrix κ μ ℝ}
    (hw : witness V D) (hu : IsUnit (M V)) :
    let H := (M V)⁻¹
    0 ≤ trace (H * N V * H) ∧ 0 ≤ rho V H ∧
    stable V (√(trace (H * N V * H)) + √(rho V H * √(froSq H))) := by
  have hi := mul_nonsing_inv (M V) ((isUnit_iff_isUnit_det _).mp hu)
  have hs : ((M V)⁻¹)ᵀ = (M V)⁻¹ := by rw [transpose_nonsing_inv,M_symm]
  refine ⟨?_,rho_nonneg hw hi,stability_exact hw hi hs⟩
  rw [← correction_trace V hs]
  exact Finset.sum_nonneg fun _ _ => fro_nonneg _

end SymplecticTomography.Certificate
