module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace TwoThresholds

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


theorem meet_charge (H A B : L) (disjoint : A ⊓ B = ⊥) :
    val (H ⊓ A) + val (H ⊓ B) ≤ val H := by
  have low : (H ⊓ A) ⊓ (H ⊓ B) ≤ A ⊓ B :=
    inf_le_inf (inf_le_right) (inf_le_right)
  rw [disjoint, le_bot_iff] at low
  have small : (H ⊓ A) ⊔ (H ⊓ B) ≤ H := sup_le inf_le_left inf_le_left
  have id := val_sup_add_val_inf (H ⊓ A) (H ⊓ B)
  rw [low, CompleteRankLattice.val_bot] at id
  linarith [strict.monotone small]

theorem full_meet (H A B : L) (sum : val (H ⊓ A) + val (H ⊓ B) = val H)
    (disjoint : A ⊓ B = ⊥) : (H ⊓ A) ⊔ (H ⊓ B) = H := by
  have low : (H ⊓ A) ⊓ (H ⊓ B) ≤ A ⊓ B :=
    inf_le_inf inf_le_right inf_le_right
  rw [disjoint, le_bot_iff] at low
  have id := val_sup_add_val_inf (H ⊓ A) (H ⊓ B)
  rw [low, CompleteRankLattice.val_bot, add_zero, sum] at id
  by_contra ne
  have le : (H ⊓ A) ⊔ (H ⊓ B) ≤ H := sup_le inf_le_left inf_le_left
  exact (strict (lt_of_le_of_ne le ne)).ne id

theorem common_reference (H G A : L) (same : val G = val H) :
    val (H ⊓ A) - val (G ⊓ A) ≤ rankDistance H G / 2 := by
  have id := val_sup_add_val_inf (H ⊓ A) (H ⊓ G)
  have a : (H ⊓ A) ⊔ (H ⊓ G) ≤ H := sup_le inf_le_left inf_le_left
  have b : (H ⊓ A) ⊓ (H ⊓ G) ≤ G ⊓ A := le_inf
    (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)
  unfold rankDistance
  linarith [strict.monotone a,strict.monotone b,val_sup_add_val_inf H G]

theorem reflected_axes (H A B : L) (a : val A = 4) (b : val B = 12)
    (h : val H = 8) (r s : ℝ) (u : val (H ⊓ A) = 4*r)
    (v : val (H ⊓ B) = 4+4*s) :
    16-val (H ⊔ B) = 4*s ∧ 16-val (H ⊔ A) = 4+4*r := by
  constructor <;> linarith [val_sup_add_val_inf H A, val_sup_add_val_inf H B]

theorem pair_commute {R : Type*} [Ring R] (twice : ∀ z : R, z+z = 0)
    (p q : R) (hp : p*p=p) (hq : q*q=q)
    (hs : (p+q)*(p+q)=p+q) : p*q=q*p := by
  rw [add_mul, mul_add, mul_add, hp, hq, add_assoc, add_left_cancel_iff,
      ← add_assoc] at hs
  have mid := add_right_cancel (hs.trans (zero_add q).symm)
  exact add_right_cancel (mid.trans (twice (q*p)).symm)

theorem kernel_invariant {R : Type*} [Ring R] (p q : R) (hp : p*p=p) :
    p*(p*q-q*p)+(p*q-q*p)*p=p*q-q*p := by
  rw [mul_sub, sub_mul, ← mul_assoc p p, hp, mul_assoc q p, hp,
      mul_assoc p q]
  abel

end TwoThresholds
