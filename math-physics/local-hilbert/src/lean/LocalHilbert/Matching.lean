module

public import LocalHilbert.Walsh

/-! The direction is fixed before the map is given. Only the
base point is selected by the averaging argument. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset
open scoped Classical
variable {k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def shortEnergy (f : Mat k → H) :=
  ∑ u : Vec k, ∑ v : Form k, hit (v u) * energy f (dyad u v)

theorem project_diagonal (f : Mat k → H) :
    (Fintype.card (Mat k) : ℝ) * shortEnergy f =
      ∑ B, changes B * (4*‖transform f B‖^2) := by
  unfold shortEnergy changes
  simp_rw [mul_sum]
  conv_rhs =>
    enter [2,B]
    rw [sum_mul]
    enter [2,u]
    rw [sum_mul]
  rw [sum_comm (f := fun B u => ∑ v : Form k, hit (v u) *
    hit (tr (B * dyad u v)) * (4 * ‖transform f B‖ ^ 2))]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (f := fun B v => hit (v u) * hit (tr (B * dyad u v)) *
    (4 * ‖transform f B‖ ^ 2))]
  apply sum_congr rfl
  intro v _
  rw [mul_left_comm,diagonal,mul_sum]
  simp only [mul_assoc]

theorem projection_mean (f : Mat k → H) : threshold k * energy f 1 ≤ shortEnergy f := by
  have hn : 0 < (Fintype.card (Mat k) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  rw [mul_left_comm,diagonal,project_diagonal,mul_sum]
  apply sum_le_sum
  intro B _
  rw [← mul_assoc,mul_one]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases bit_cases (tr B) with h|h
  · rw [h,hit_zero,mul_zero]
    unfold changes
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (by unfold hit; split <;> norm_num) (by unfold hit; split <;> norm_num)
  · rw [h,hit_one,mul_one]
    exact odd_changes h

/-- The cap concerns squared lengths and may be zero. -/
def Short (f : Mat k → H) (b : ℝ) :=
  ∀ A T : Mat k, rank T = 1 → dist (f (A+T)) (f A)^2 ≤ b

omit [InnerProductSpace ℝ H] in
theorem short_bound {f : Mat k → H} {b : ℝ} (h : Short f b) :
    shortEnergy f ≤ weight k * ((Fintype.card (Mat k) : ℝ) * b) := by
  rw [shortEnergy,←sum_weight,sum_mul]
  apply sum_le_sum
  intro u _
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  rcases bit_cases (v u) with he|he
  · simp [he]
  rw [he,hit_one,one_mul,one_mul]
  simpa [energy] using sum_le_sum (s:=univ) (fun A _ => h A _ (dyad_step he).1)

theorem matching_mean {f : Mat k → H} {b : ℝ} (h : Short f b) :
    energy f 1 ≤ (Fintype.card (Mat k) : ℝ) * (ratio k * b) := by
  apply le_of_mul_le_mul_left _ (threshold_pos k)
  apply (projection_mean f).trans
  apply (short_bound h).trans
  rw [←ratio_mul]
  exact le_of_eq (by ring)

theorem matching {f : Mat k → H} {b : ℝ} (h : Short f b) :
    ∃ A, dist (f (A+1)) (f A)^2 ≤ ratio k*b := by
  by_contra! h'
  have bad := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun A _ => h' A)
  exact not_lt_of_ge (matching_mean h) (by simpa [energy] using bad)

def post (T : Vec k ≃ₗ[Bit] Vec k) (A : Mat k) : Mat k := T.toLinearMap * A

theorem post_add (T : Vec k ≃ₗ[Bit] Vec k) (A X : Mat k) :
    post T (A+X) = post T A + post T X := mul_add _ _ _

theorem post_rank (T : Vec k ≃ₗ[Bit] Vec k) (A : Mat k) :
    rank (post T A) = rank A := by
  have he : LinearMap.ker (post T A) = LinearMap.ker A := by
    ext x
    simp [post,mul_apply_eq_comp]
  exact Nat.add_right_cancel (by rw [dimensions,he,dimensions] : _ =
    rank A + Module.finrank Bit (LinearMap.ker (post T A)))

theorem post_id (T : Vec k ≃ₗ[Bit] Vec k) : post T 1 = T.toLinearMap := mul_one _

theorem invertible_direction (T : Vec k ≃ₗ[Bit] Vec k) {f : Mat k → H} {b : ℝ}
    (h : Short f b) : ∃ A, dist (f (A+T.toLinearMap)) (f A)^2 ≤ ratio k*b := by
  have hs : Short (fun A => f (post T A)) b := by
    intro A X r
    simp only [post_add]
    exact h _ _ ((post_rank T X).trans r)
  obtain ⟨A,hA⟩ := matching hs
  rw [post_add,post_id] at hA
  exact ⟨_,hA⟩

end LocalHilbert
