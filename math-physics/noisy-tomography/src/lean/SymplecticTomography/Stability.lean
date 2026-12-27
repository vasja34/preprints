import SymplecticTomography.Norms

/-! A global estimate on pairs of valid data for a fixed design. -/
noncomputable section
open Matrix Real

namespace SymplecticTomography.Certificate

variable {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ] [LinearOrder ι]
  {V : μ → Label ι} {T : Matrix κ μ ℝ} {H : Sq μ} {X G G' : Form ι}

def bounds (V : μ → Label ι) (H : Sq μ) (K : ℝ) :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ trace (H * N V * H) ≤ a^2 ∧
    froSq H ≤ b^2 ∧ rho V H * b ≤ c^2 ∧ a + c ≤ K

def stable (V : μ → Label ι) (K : ℝ) := ∀ G ∈ model ι, ∀ G' ∈ model ι,
  √(froSq (G - G')) ≤ K * √(normSq (values V G - values V G'))

variable [DecidableEq μ]

theorem residual_bound (hw : witness V T) (hi : M V * H = 1) (hs : Hᵀ = H)
    (hx : Xᵀ = X) :
    froSq (turn X - correction V H X) ≤ residualForm V H X X * rho V H := by
  rw [fro_sum, ← residual_trace, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← residual_entry hx hs]
  exact residual_cauchy hw hi hs hx (unit_symm _ _)

theorem rho_nonneg (hw : witness V T) (hi : M V * H = 1) : 0 ≤ rho V H := by
  rw [← residual_trace]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    residual_pos hw hi (unit_symm _ _)

theorem estimate (hw : witness V T) (hi : M V * H = 1) (hs : Hᵀ = H)
    {K : ℝ} (hk : bounds V H K) (hx : Xᵀ = X) (hsec : B X X ≤ 0) :
    √(froSq X) ≤ K * √(normSq (values V X)) := by
  obtain ⟨a,b,c,ha,hb,hc,ha',hb',hc',hK⟩ := hk
  let y := values V X
  let U := correction V H X
  let C := turn X - U
  have hy := norm_nonneg y
  have hu : √(froSq U) ≤ a * √(normSq y) := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow, sq_sqrt hy]
    exact (correction_bound V hs y).trans (mul_le_mul_of_nonneg_right ha' hy)
  have hr : residualForm V H X X ≤ b * normSq y := by
    rw [residualForm]
    have ht := bilinear_bound H y hb hb'
    change B X X - pair H y y ≤ _
    linarith
  have hv : √(froSq C) ≤ c * √(normSq y) := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow, sq_sqrt hy]
    refine (residual_bound hw hi hs hx).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right hr (rho_nonneg hw hi))
    rw [mul_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc' hy
  have he : U + C = turn X := add_sub_cancel _ _
  calc
    _ = √(froSq (U+C)) := by rw [he, fro_turn hx]
    _ ≤ _ := (fro_triangle U C).trans ((add_le_add hu hv).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hK (sqrt_nonneg _)))

omit [DecidableEq μ] [Fintype μ] [LinearOrder ι] in
theorem values_sub (V : μ → Label ι) (X Y : Form ι) :
    values V (X - Y) = values V X - values V Y := by
  ext; simp [values,energy,pair,Matrix.sub_mulVec,dotProduct_sub]

theorem stability (hw : witness V T) (hi : M V * H = 1) (hs : Hᵀ = H)
    {K : ℝ} (hk : bounds V H K) : stable V K := by
  intro G hg G' hg'
  rw [← values_sub]
  apply estimate hw hi hs hk (by rw [transpose_sub,symmetric hg.1,symmetric hg'.1])
  by_cases h : G = G'
  · simp [h,B]
  exact (secant hg hg' h).le

theorem stability_exact (hw : witness V T) (hi : M V * H = 1) (hs : Hᵀ = H) :
    stable V (√(trace (H * N V * H)) + √(rho V H * √(froSq H))) := by
  have hs₁ : 0 ≤ trace (H * N V * H) := by
    rw [← correction_trace V hs]
    exact Finset.sum_nonneg fun _ _ => fro_nonneg _
  have h₁ := mul_nonneg (rho_nonneg hw hi) (sqrt_nonneg (froSq H))
  apply stability hw hi hs
  refine ⟨_, √(froSq H), _, sqrt_nonneg _, sqrt_nonneg _, sqrt_nonneg _, ?_, ?_, ?_, le_rfl⟩
  · exact (sq_sqrt hs₁).symm.le
  · exact (sq_sqrt (fro_nonneg _)).symm.le
  · exact (sq_sqrt h₁).symm.le

end SymplecticTomography.Certificate
