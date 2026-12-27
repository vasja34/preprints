module

public import LocalHilbert.Sharp

/-! The exceptional base points in any matching can be counted separately. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset
open scoped Classical
variable {k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def perm (T : Vec k ≃ₗ[Bit] Vec k) : Equiv.Perm (Mat k) where
  toFun := post T
  invFun := post T.symm
  left_inv _ := LinearMap.ext fun _ => T.symm_apply_apply _
  right_inv _ := LinearMap.ext fun _ => T.apply_symm_apply _

omit [InnerProductSpace ℝ H] in
theorem transported (T : Vec k ≃ₗ[Bit] Vec k) (f : Mat k → H) :
    energy (fun B => f (post T B)) 1 = energy f T.toLinearMap := by
  unfold energy
  simp only [post_add,post_id]
  exact Equiv.sum_comp (perm T) (fun B => dist (f (B+T.toLinearMap)) (f B)^2)

theorem prescribed_mean (T : Vec k ≃ₗ[Bit] Vec k) {f : Mat k → H} {b : ℝ} (h : Short f b) :
    energy f T.toLinearMap ≤ (Fintype.card (Mat k) : ℝ) * (ratio k * b) := by
  rw [← transported T]
  apply matching_mean
  intro B X r
  simp only [post_add]
  exact h _ _ ((post_rank T X).trans r)

def exceptional (f : Mat k → H) (D : Mat k) (η : ℝ) :=
  univ.filter (fun B => η ≤ dist (f (B+D)) (f B))

theorem tail (T : Vec k ≃ₗ[Bit] Vec k) {f : Mat k → H} {b η : ℝ} (h : Short f b)
    (hη : 0 ≤ η) :
    ((exceptional f T.toLinearMap η).card : ℝ)*η^2 ≤
      (Fintype.card (Mat k) : ℝ)*(ratio k*b) := by
  apply le_trans _ (prescribed_mean T h)
  let S := exceptional f T.toLinearMap η
  let w (B : Mat k) := dist (f (B+T.toLinearMap)) (f B)^2
  have ht : ∑ _ ∈ S, η^2 ≤ ∑ B ∈ S, w B :=
    sum_le_sum fun _ hB => pow_le_pow_left₀ hη (mem_filter.mp hB).2 _
  rw [sum_const,nsmul_eq_mul] at ht
  exact ht.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)

end LocalHilbert
