module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace Survival

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

/-- Rank of the image of B after forgetting A, with both in a fixed window. -/
def windowImage (B A : L) : ℝ := val (B ⊔ A) - val A

theorem source_kernel (B A : L) : windowImage B A = val B - val (B ⊓ A) := by
  unfold windowImage
  linarith [val_sup_add_val_inf B A]

theorem image_nonneg (B A : L) : 0 ≤ windowImage B A :=
  sub_nonneg.mpr (strict.monotone le_sup_right)

theorem diagonal {B A : L} (h : A ≤ B) : windowImage B A = val B - val A := by
  rw [windowImage,sup_eq_left.mpr h]

theorem adjacent (B D A : L) :
    windowImage B A = (val D - val A) - (val D - val (B ⊔ A)) := by
  unfold windowImage
  ring

theorem add_loses {P Q : L} (h : P ≤ Q) (S : L) :
    val (Q ⊔ S) - val (P ⊔ S) ≤ val Q - val P := by
  linarith [strict.monotone (inf_le_inf_right S h),
    val_sup_add_val_inf Q S, val_sup_add_val_inf P S]

theorem window_compare {P Q A B : L} (h : P ≤ Q) (g : A ≤ B) :
    |windowImage Q B - windowImage P A| ≤
      val Q - val P + 2*(val B - val A) := by
  have t := add_loses h B
  have u := add_loses g P
  rw [sup_comm B P, sup_comm A P] at u
  have x := strict.monotone (sup_le_sup h g)
  have y := strict.monotone h
  have z := strict.monotone g
  unfold windowImage
  rw [abs_le]
  constructor <;> linarith

theorem window_lipschitz {P Q A B : L} (h : P ≤ Q) (g : A ≤ B)
    (k change : ℝ) (hs : val Q - val P ≤ k*change) (ht : val B - val A ≤ k*change) :
    |windowImage Q B - windowImage P A| ≤ 3*k*change := by
  linarith [window_compare h g]

theorem through_intersection {r s t a b k : ℝ}
    (hu : |r-s| ≤ 3*k*a) (hv : |t-s| ≤ 3*k*b) :
    |r-t| ≤ 3*k*(a+b) := by
  have h := abs_sub_le r s t
  rw [abs_sub_comm s t] at h
  linarith

theorem full_subobject {A B : L} (h : A ≤ B) (size : val A = val B) : A = B := by
  by_contra z
  exact (strict (lt_of_le_of_ne h z)).ne size

theorem marked_split {P Q B : L} (p : P ≤ B) (q : Q ≤ B)
    (complete : val P + val Q = val B + val (P ⊓ Q)) : P ⊔ Q = B := by
  apply full_subobject (sup_le p q)
  linarith [val_sup_add_val_inf P Q]


end Survival
