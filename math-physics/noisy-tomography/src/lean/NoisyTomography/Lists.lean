import NoisyTomography.Design
import SymplecticTomography.Design1
import SymplecticTomography.Design2
import SymplecticTomography.Design3
import SymplecticTomography.Design4

/-! Recover the sharp threshold for both normalizations of the certified lists. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

open IntegerTest
variable {g n d : ℕ}

def usable (V : Fin n → Label (Fin g)) :=
  (∀ i, V i ≠ 0) ∧ ∃ γ : ℝ, spectralFloor (M V)⁻¹ γ ∧ Sharp V γ

def both (D : Data g n d) :=
  let V := design g n D.labels
  usable V ∧ usable (unitDirections V)

theorem checked_design [NeZero d] [NeZero n] (D : Data g n d) (h : check D = true) :
    both D := by
  let v := grid g n D.labels
  let V := design g n D.labels
  let T : Table d n := table D.negative
  let P : Table n n := table D.numerator
  let H := (D.denominator : ℝ)⁻¹ • liftZ P
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h,_⟩,_⟩,_⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd,_⟩,hf⟩,hp⟩,ht⟩,_⟩,hi⟩,_⟩,_⟩ := h
  have hw : witness V (liftZ T) := witness_sound hd ht
  have hin : M V * H = 1 := inverse_sound hf hi
  have hwpos (i) : 0 < liftRow (weight v) i :=
    Int.cast_pos.mpr (of_decide_eq_true (all_iff.mp hp i))
  have hu : M (unitDirections V) * weighted (liftRow (weight v)) H = 1 := unit_inverse (w_eq v) hwpos hin
  change usable V ∧ usable (unitDirections V)
  have vp (i) : 0 < normSq (V i) := by
    have z := hwpos i
    rw [w_eq v] at z
    exact z
  constructor
  · refine ⟨fun i he => (vp i).ne' (norm_zero.mpr he),?_⟩
    rw [Matrix.inv_eq_right_inv hin]
    exact design_threshold hw hin
  · refine ⟨fun i he => ?_,?_⟩
    · have := norm_units V i (vp i)
      rw [norm_zero.mpr he] at this
      exact zero_ne_one this
    rw [Matrix.inv_eq_right_inv hu]
    exact design_threshold (unit_witness (w_eq v) hwpos hw) hu

theorem four_lists :
    both Design1.data ∧ both Design2.data ∧ both Design3.data ∧ both Design4.data :=
  ⟨checked_design _ Design1.checked, checked_design _ Design2.checked,
   checked_design _ Design3.checked, checked_design _ Design4.checked⟩

end NoisyTomography
