module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace CycleBirths

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

/-- The length of the cycle image in the quotient by later boundaries. -/
def across (cycles boundaries : L) : ℝ :=
  val (cycles ⊔ boundaries) - val boundaries

theorem across_eq (Z B : L) : across Z B = val Z - val (Z ⊓ B) := by
  unfold across
  linarith [val_sup_add_val_inf Z B]

theorem projection_kernel (Z C B : L) (active : Z ≤ C) (closed : B ⊓ C ≤ Z) :
    Z ⊓ B = B ⊓ C := by
  exact le_antisymm (le_inf inf_le_right (inf_le_left.trans active))
    (le_inf closed inf_le_left)

theorem three_images (Z C B : L) (active : Z ≤ C) (closed : B ⊓ C ≤ Z)
    (size lower outgoing : ℝ) (kernel : val Z = size - lower)
    (projected : val B - val (B ⊓ C) = outgoing) :
    across Z B = size - lower - val B + outgoing := by
  rw [across_eq, projection_kernel Z C B active closed]
  linarith

theorem gain_drops {U V : L} (nested : U ≤ V) (C : L) :
    val (V ⊔ C) - val (U ⊔ C) ≤ val V - val U := by
  linarith [val_sup_add_val_inf V C, val_sup_add_val_inf U C,
    strict.monotone (inf_le_inf_right C nested)]

theorem positive_bar {U V B D : L} (born : U ≤ V) (later : B ≤ D) :
    0 ≤ across V B - across U B - across V D + across U D := by
  have h := gain_drops (sup_le_sup_right born B) D
  rw [sup_assoc, sup_eq_right.mpr later, sup_assoc, sup_eq_right.mpr later] at h
  unfold across
  linarith

theorem positive_last {U V : L} (born : U ≤ V) (B : L) :
    0 ≤ across V B - across U B := by
  unfold across
  linarith [strict.monotone (sup_le_sup_right born B)]

def rankFormula (c a d e : ℝ) : ℝ := c - a - d + e

def layer (r current previous : ℝ) : ℝ := r - (current - previous)

theorem rank_change (k c a d e a' d' e' a₀ d₀ e₀ : ℝ) :
    rankFormula (k*c) a d e - rankFormula ((k-1)*c) a' d' e' -
      rankFormula c a₀ d₀ e₀ =
    layer a₀ a a' + layer d₀ d d' - layer e₀ e e' := by
  unfold rankFormula layer
  ring

theorem diagonal_change (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ a + d - 0 := by linarith

theorem all_layers_vanish (a d e : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (atLeft : a + d = 0) (corner : a + d - e = 0) :
    a = 0 ∧ d = 0 ∧ e = 0 := by
  constructor
  · linarith
  constructor <;> linarith

end CycleBirths
