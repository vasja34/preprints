module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace BrownianNeighbours

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


def Splits (C A B : L) : Prop := C = (C ⊓ A) ⊔ (C ⊓ B)

def missing (C A B : L) : ℝ := val C - val (C ⊓ A) - val (C ⊓ B)

theorem subcells {A B : L} (ab : A ⊓ B = ⊥) (C D : L) :
    val ((C ⊓ A) ⊔ (D ⊓ B)) = val (C ⊓ A) + val (D ⊓ B) := by
  have h : (C ⊓ A) ⊓ (D ⊓ B) ≤ A ⊓ B := inf_le_inf inf_le_right inf_le_right
  rw [ab, le_bot_iff] at h
  have e := val_sup_add_val_inf (C ⊓ A) (D ⊓ B)
  rwa [h, CompleteRankLattice.val_bot, add_zero] at e

theorem missing_nonneg {A B : L} (ab : A ⊓ B = ⊥) (C : L) : 0 ≤ missing C A B := by
  have h : (C ⊓ A) ⊔ (C ⊓ B) ≤ C := sup_le inf_le_left inf_le_left
  unfold missing
  linarith [strict.monotone h, subcells ab C C]

theorem zero_iff_split {A B : L} (ab : A ⊓ B = ⊥) (C : L) :
    missing C A B = 0 ↔ Splits C A B := by
  have h : (C ⊓ A) ⊔ (C ⊓ B) ≤ C := sup_le inf_le_left inf_le_left
  unfold missing Splits
  constructor
  · intro e
    by_contra ne
    linarith [strict (lt_of_le_of_ne h (Ne.symm ne)), subcells ab C C]
  · intro e
    linarith [congrArg val e, subcells ab C C]

def slice (H K A : L) : L := H ⊔ (K ⊓ A)

theorem slice_eq {A B H K : L} (hk : H ≤ K) (h : Splits H A B) :
    slice H K A = (K ⊓ A) ⊔ (H ⊓ B) := by
  apply le_antisymm
  · apply sup_le _ le_sup_left
    exact le_trans (le_of_eq h) (sup_le_sup (inf_le_inf_right _ hk) le_rfl)
  exact sup_le le_sup_right (le_trans inf_le_left le_sup_left)

theorem two_slices {A B H K : L} (ab : A ⊓ B = ⊥) (hk : H ≤ K)
    (h : Splits H A B) (k : Splits K A B) :
    slice H K A ⊔ slice H K B = K ∧ slice H K A ⊓ slice H K B = H := by
  have j : slice H K A ⊔ slice H K B = K := by
    apply le_antisymm (sup_le (sup_le hk inf_le_left) (sup_le hk inf_le_left))
    exact le_trans (le_of_eq k) (sup_le_sup le_sup_right le_sup_right)
  refine ⟨j, ?_⟩
  have lower : H ≤ slice H K A ⊓ slice H K B := le_inf le_sup_left le_sup_left
  by_contra ne
  have t := strict (lt_of_le_of_ne lower (Ne.symm ne))
  have e := val_sup_add_val_inf (slice H K A) (slice H K B)
  rw [j] at e
  have e₁ := congrArg val (slice_eq hk h)
  have hh : Splits H B A := by unfold Splits; rw [sup_comm]; exact h
  have e₂ := congrArg val (slice_eq hk hh)
  rw [subcells ab] at e₁
  rw [subcells ((inf_comm B A).trans ab)] at e₂
  have h0 := (zero_iff_split ab H).mpr h
  have k0 := (zero_iff_split ab K).mpr k
  unfold missing at h0 k0
  linarith

def admitted (E H K A B : L) : L := (E ⊓ slice H K A) ⊔ (E ⊓ slice H K B)

theorem one_step {A B H K : L} (ab : A ⊓ B = ⊥) (hk : H ≤ K)
    (h : Splits H A B) (k : Splits K A B) (E : L) :
    (val (E ⊓ slice H K A) + val (E ⊓ slice H K B)) / 2 =
     (val (E ⊓ K) + val (E ⊓ H)) / 2 - (val (E ⊓ K) - val (admitted E H K A B)) / 2 ∧
    0 ≤ val (E ⊓ K) - val (admitted E H K A B) := by
  obtain ⟨j,m⟩ := two_slices ab hk h k
  have e := val_sup_add_val_inf (E ⊓ slice H K A) (E ⊓ slice H K B)
  have eq : (E ⊓ slice H K A) ⊓ (E ⊓ slice H K B) = E ⊓ H := by
    rw [inf_assoc, inf_left_comm (slice H K A), ← inf_assoc E E, inf_idem, m]
  rw [eq] at e
  have d : admitted E H K A B ≤ E ⊓ K := by
    apply sup_le
    · exact inf_le_inf_left E (le_trans le_sup_left (le_of_eq j))
    exact inf_le_inf_left E (le_trans le_sup_right (le_of_eq j))
  exact ⟨by unfold admitted; linarith, sub_nonneg.mpr (strict.monotone d)⟩

theorem adjacent {A B H K E : L} (hk : H ≤ K)
    (ek : Splits (E ⊓ K) A B) : admitted E H K A B = E ⊓ K := by
  apply le_antisymm
  · exact sup_le (inf_le_inf_left _ (sup_le hk inf_le_left))
      (inf_le_inf_left _ (sup_le hk inf_le_left))
  apply le_trans (le_of_eq ek)
  rw [inf_assoc, inf_assoc E K B]
  exact sup_le_sup (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_right)


theorem supercell (C D A : L) :
    val (C ⊓ A) + val (D ⊓ A) ≤ val ((C ⊔ D) ⊓ A) + val ((C ⊓ D) ⊓ A) := by
  have j : (C ⊓ A) ⊔ (D ⊓ A) ≤ (C ⊔ D) ⊓ A :=
    sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  have m : (C ⊓ A) ⊓ (D ⊓ A) = (C ⊓ D) ⊓ A := by
    rw [inf_assoc, inf_left_comm A, inf_idem, inf_assoc]
  have r := val_sup_add_val_inf (C ⊓ A) (D ⊓ A)
  rw [m] at r
  linarith [strict.monotone j]

theorem intersection_split {A B C D : L} (ab : A ⊓ B = ⊥)
    (c : Splits C A B) (d : Splits D A B) : Splits (C ⊓ D) A B := by
  have x := (zero_iff_split ab C).mpr c
  have y := (zero_iff_split ab D).mpr d
  have z := missing_nonneg ab (C ⊔ D)
  have w := missing_nonneg ab (C ⊓ D)
  apply (zero_iff_split ab _).mp
  unfold missing at *
  linarith [supercell C D A, supercell C D B, val_sup_add_val_inf C D]

theorem exact_adjacent {A B E H K : L} (ab : A ⊓ B = ⊥) (hk : H ≤ K)
    (h : Splits H A B) (k : Splits K A B) (e : Splits E A B) :
    (val (E ⊓ slice H K A) + val (E ⊓ slice H K B)) / 2 =
    (val (E ⊓ K) + val (E ⊓ H)) / 2 := by
  have r := (one_step ab hk h k E).1
  rwa [adjacent hk (intersection_split ab e k), sub_self, zero_div, sub_zero] at r

end BrownianNeighbours
