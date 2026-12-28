module

public import CycleBirths.Images

@[expose] public section
noncomputable section
namespace CycleBirths

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

/-- A length drop in a descending chain after adjoining X. -/
def vertical (P : ℕ → L) (X : L) (i : ℕ) : ℝ :=
  val (P i ⊔ X) - val (P (i+1) ⊔ X)

/-- The lateral increment between two chains at a fixed level. -/
def lateral (P Q : ℕ → L) (Y : L) (i : ℕ) : ℝ :=
  val (Q i ⊔ Y) - val (P i ⊔ Y)

theorem drop_identity (P Q : ℕ → L) (Y : L) (i : ℕ) :
    vertical Q Y i = lateral P Q Y i - lateral P Q Y (i+1) + vertical P Y i := by
  unfold vertical lateral
  ring

theorem smaller_drop (P : ℕ → L) (hP : Antitone P) {X Y : L} (hXY : X ≤ Y) (i : ℕ) :
    vertical P Y i ≤ vertical P X i := by
  have h := gain_drops (sup_le_sup_right
    (hP (show i ≤ i+1 by omega)) X) Y
  rw [sup_assoc, sup_eq_right.mpr hXY, sup_assoc, sup_eq_right.mpr hXY] at h
  exact h

theorem one_rise (P Q : ℕ → L) (hP : Antitone P) {X Y : L} (hXY : X ≤ Y)
    (he : Antitone (lateral P Q Y)) (i : ℕ) :
    max (vertical Q Y i - vertical P X i) 0 ≤
      lateral P Q Y i - lateral P Q Y (i+1) := by
  have h := smaller_drop P hP hXY i
  rw [drop_identity P Q]
  exact max_le (by linarith) (sub_nonneg.mpr (he (Nat.le_succ i)))

theorem ordered_charge (P Q : ℕ → L) (hP : Antitone P) (incl : ∀ i, P i ≤ Q i)
    {X Y : L} (hXY : X ≤ Y) (he : Antitone (lateral P Q Y)) (depth : ℕ) :
    ∑ i ∈ Finset.range depth, max (vertical Q Y i - vertical P X i) 0 ≤
      lateral P Q Y 0 := by
  have h := Finset.sum_le_sum (s := Finset.range depth)
    (fun i _ => one_rise P Q hP hXY he i)
  rw [Finset.sum_range_sub'] at h
  have hn : 0 ≤ lateral P Q Y depth :=
    sub_nonneg.mpr (strict.monotone (sup_le_sup_right (incl depth) _))
  linarith

theorem total_finite_cost {ι : Type*} (s : Finset ι) (weights charges : ι → ℝ)
    (rise : ι → ℕ → ℝ) (depth : ℕ) (hw : ∀ i ∈ s, 0 ≤ weights i)
    (bound : ∀ i ∈ s, ∑ j ∈ Finset.range depth, rise i j ≤ charges i) :
    ∑ i ∈ s, weights i * ∑ j ∈ Finset.range depth, rise i j ≤
    ∑ i ∈ s, weights i * charges i :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (bound i hi) (hw i hi)

end CycleBirths
