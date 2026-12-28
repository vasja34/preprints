module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace OneTail

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

/-- The loss of a distinguished subspace against one additional constraint. -/
def loss (A B : L) : ℝ := val A - val (A ⊓ B)

theorem loss_pos (A B : L) : 0 ≤ loss A B :=
  sub_nonneg.mpr (strict.monotone inf_le_left)

theorem shrink (A B C : L) (h : A ≤ B) : loss A C ≤ loss B C := by
  have hi := strict.monotone (sup_le_sup_right h C)
  unfold loss
  linarith [val_sup_add_val_inf A C,val_sup_add_val_inf B C]

theorem directed_triangle (A B C : L) : loss A C ≤ loss A B + loss B C := by
  have h := shrink (A ⊓ B) B C inf_le_right
  have hi : A ⊓ B ⊓ C ≤ A ⊓ C := inf_le_inf_right _ inf_le_left
  unfold loss at *
  linarith [strict.monotone hi]

theorem intersection_cost (A B C : L) : loss A (B ⊓ C) ≤ loss A B + loss A C := by
  have h := shrink (A ⊓ B) A C inf_le_left
  unfold loss at *
  rw [←inf_assoc]
  linarith

theorem switch (A B : L) (h : val A = val B) : loss A B = loss B A := by
  unfold loss
  rw [inf_comm,h]

theorem reduction {M : Type*} [CompleteRankLattice M] (R : L → M)
    (hr : Monotone R) (h : ∀ A, val (R A) = val A) (A B : L) :
    loss (R A) (R B) ≤ loss A B := by
  have hi := strict.monotone (le_inf (hr (inf_le_left : A ⊓ B ≤ A))
      (hr (inf_le_right : A ⊓ B ≤ B)))
  unfold loss
  rw [h] at hi ⊢
  linarith

theorem transfer (A B C : L) (r1 r2 out : ℝ)
    (hb : r1 = loss A B) (ht : r2 = loss A (B ⊓ C))
    (ho : out = loss (A ⊓ B) C) : out = r2-r1 := by
  unfold loss at *
  rw [←inf_assoc] at ht
  linarith

theorem image_loss (E F K : L) (h : F ≤ E) :
    loss E K - loss F K ≤ val E - val F := by
  have h' := strict.monotone (inf_le_inf_right K h)
  unfold loss
  linarith

/-- The common product domain is charged once in the comparison of two images. -/
theorem common_image (E F K : L) (h : val E = val F) :
    |loss E K - loss F K| ≤ loss E F := by
  have a := image_loss E (E ⊓ F) K inf_le_left
  have b := image_loss F (E ⊓ F) K inf_le_right
  have c := shrink (E ⊓ F) E K inf_le_left
  have d := shrink (E ⊓ F) F K inf_le_right
  change _ ≤ val E - val (E ⊓ F)
  rw [abs_le]
  constructor <;> linarith

theorem many {ι : Type*} (A : L) (s : Finset ι) (B : ι → L) :
    val A - (∑ i ∈ s, loss A (B i)) ≤ val (A ⊓ (⨅ i ∈ s, B i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := intersection_cost A (B i) (⨅ j ∈ s, B j)
    unfold loss at h
    rw [Finset.sum_insert hi, Finset.iInf_insert]
    unfold loss at ih ⊢
    linarith

theorem joint {ι : Type*} (A : L) (s : Finset ι) (B : ι → L) (e : ι → ℝ)
    (h : ∀ i ∈ s, loss A (B i) ≤ e i)
    (mass : ∑ i ∈ s, e i ≤ val A/2) :
    val A/2 ≤ val (⨅ i ∈ s, B i) := by
  have m := many A s B
  have k := Finset.sum_le_sum h
  have hi := strict.monotone (inf_le_right : A ⊓ (⨅ i ∈ s, B i) ≤ (⨅ i ∈ s, B i))
  linarith

end OneTail
