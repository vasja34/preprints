module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace TwoCopies

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


theorem restrict_sum (P Q U : L) (mass : val (P ⊓ U) + val (Q ⊓ U) =
    val ((P ⊔ Q) ⊓ U) + val ((P ⊓ Q) ⊓ U)) :
    (P ⊓ U) ⊔ (Q ⊓ U) = (P ⊔ Q) ⊓ U := by
  have sub : (P ⊓ U) ⊔ (Q ⊓ U) ≤ (P ⊔ Q) ⊓ U :=
    sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  have h := val_sup_add_val_inf (P ⊓ U) (Q ⊓ U)
  have e : (P ⊓ U) ⊓ (Q ⊓ U) = (P ⊓ Q) ⊓ U := by
    simp [inf_left_comm,inf_comm]
  rw [e] at h
  by_contra ne
  linarith [strict (lt_of_le_of_ne sub ne)]

theorem denominator (LP CQ LQ : L) (c l p q : ℝ)
    (mass : val LP = l*p) (more : val CQ = c*q)
    (common : LP ⊓ CQ = LQ) (both : val LQ = l*q) :
    c*p - val (LP ⊔ CQ) = (c-l)*(p-q) := by
  have h := val_sup_add_val_inf LP CQ
  rw [common, both, mass, more] at h
  linarith

theorem project_bound (S R K : L) :
    val ((S ⊔ R) ⊓ K) ≤ val S - val (S ⊓ R) + val (R ⊓ K) := by
  have h := val_sup_add_val_inf R ((S ⊔ R) ⊓ K)
  have e : R ⊓ ((S ⊔ R) ⊓ K) = R ⊓ K := by
    rw [← inf_assoc, inf_eq_left.mpr (show R ≤ S ⊔ R from le_sup_right)]
  have l : R ⊔ ((S ⊔ R) ⊓ K) ≤ S ⊔ R := sup_le le_sup_right inf_le_left
  rw [e] at h
  linarith [strict.monotone l, val_sup_add_val_inf S R]

theorem restrict_image (U V K : L) (sub : V ≤ U) :
    val (U ⊓ K) ≤ val (V ⊓ K) + (val U - val V) := by
  linarith [val_sup_add_val_inf U K, val_sup_add_val_inf V K,
    strict.monotone (sup_le_sup sub (le_refl K))]

theorem pay (U V S R K : L) (x y : ℝ)
    (sub : V ≤ U) (target : V ≤ S ⊔ R)
    (cost : val U-val V ≤ x) (rem : val (R ⊓ K) ≤ y)
    (pos : 0 ≤ val (S ⊓ R)) :
    val (U ⊓ K) ≤ val S + x + y := by
  linarith [restrict_image U V K sub,
    strict.monotone (inf_le_inf_right K target), project_bound S R K]

theorem close (P Q : L) (s : P ≤ Q)
    (h : ∀ ε : ℝ, 0 < ε → val Q ≤ val P + ε) : P = Q := by
  by_contra ne
  have t := strict (lt_of_le_of_ne s ne)
  linarith [h ((val Q-val P)/2) (by linarith)]

theorem projection (x y full witness : ℝ) :
    (x+y-full)-(y-witness) = x-full+witness := by ring

end TwoCopies
