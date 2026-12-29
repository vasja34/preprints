module

public import FlagResolution.Phases

/-! # Pairwise probability bounds for indicators with different signed indices -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Set

section
variable {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
  {s t u : Set ι}

def control (μ : Measure ι) (s t : Set ι) := μ.real (s ∩ t) ≤ μ.real s * μ.real t

theorem complementary (a : MeasurableSet s) (b : MeasurableSet t) (v : control μ s t) :
    control μ sᶜ tᶜ := by
  unfold control at *
  rw [← compl_union,probReal_compl_eq_one_sub (a.union b),
    probReal_compl_eq_one_sub a,probReal_compl_eq_one_sub b]
  linarith [measureReal_union_add_inter (μ := μ) (s := s) b]

theorem opposite (h : s ∩ t = ∅ ∨ s ∪ t = univ) (b : MeasurableSet t) : control μ s t := by
  unfold control
  rcases h with e | e
  · rw [e,measureReal_empty]
    exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · have y := measureReal_union_add_inter (μ := μ) (s := s) b
    rw [e,probReal_univ] at y
    have f (a : Set ι) : 0 ≤ 1 - μ.real a :=
      sub_nonneg.mpr ((measureReal_mono (μ := μ) (subset_univ a)).trans_eq probReal_univ)
    linarith [mul_nonneg (f s) (f t)]

/-- A single different key suffices. No joint independence is used. -/
theorem two_bounds {a b c r : ℝ} (u : r ≤ a*b) (v : r ≤ a*c) :
    r ≤ (a+b+c)^2/8 := by
  linarith [sq_nonneg (a-b-c)]

theorem three_bounds (a : control μ s t) (b : control μ s u) :
    μ.real (s ∩ t ∩ u) ≤ (μ.real s + μ.real t + μ.real u)^2 / 8 :=
  two_bounds ((measureReal_mono inter_subset_left).trans a)
    ((measureReal_mono (inter_subset_inter_left_or_right s t u)).trans b)
where
  inter_subset_inter_left_or_right (s t u : Set ι) : s ∩ t ∩ u ⊆ s ∩ u :=
    fun _ h => ⟨h.1.1,h.2⟩

end

namespace Bit
variable {m : ℕ} {a b c : Bit m}

theorem edge {a b : Bit m} (j : a.j = b.j) (x : a.a ≤ 0) (y : ¬ b.a ≤ 0) :
    a.event ∩ b.event = ∅ ∨ a.event ∪ b.event = univ := by
  simp only [event,side,j,ite_eq_left x,ite_eq_right y]
  rcases lt_or_ge a.x b.x with l | l
  · left
    apply Set.eq_empty_of_forall_notMem
    intro u h
    exact l.not_ge (le_trans h.2 h.1)
  · right
    apply Set.eq_univ_of_forall
    intro u
    exact (le_total (u b.j) a.x).imp_right (fun k => l.trans k)

theorem negative (ne : a.key ≠ b.key) : control (law m) a.event b.event := by
  by_cases j : a.j = b.j
  · apply opposite _ _ b.meas
    by_cases x : a.a ≤ 0 <;> by_cases y : b.a ≤ 0
    · exact False.elim (ne (by simp [key,j,x,y]))
    · exact edge j x y
    · rw [inter_comm,union_comm]
      exact edge j.symm y x
    · exact False.elim (ne (by simp [key,j,x,y]))
  · rw [control,a.probability,b.probability]
    exact (two_coords j a.side b.side).le

def result (a : Bit m) (win : Bool) := if win then a.event else a.eventᶜ

theorem result_pair (w : Bool) (ne : a.key ≠ b.key) :
    control (law m) (a.result w) (b.result w) := by
  cases w
  · exact complementary _ a.meas b.meas (negative ne)
  · exact negative ne

theorem all_or_none (w : Bool) (diff : ¬ (a.key = b.key ∧ b.key = c.key)) :
    (law m).real (a.result w ∩ b.result w ∩ c.result w) ≤
      ((law m).real (a.result w) + (law m).real (b.result w) +
        (law m).real (c.result w))^2/8 := by
  by_cases x : a.key = b.key
  · have y : c.key ≠ b.key := fun h => diff ⟨x,h.symm⟩
    have z : c.key ≠ a.key := by rwa [x]
    rw [inter_comm (a.result w ∩ _),← inter_assoc,add_comm (_+_) _,← add_assoc]
    exact three_bounds _ (result_pair w z) (result_pair w y)
  by_cases y : a.key = c.key
  · have t : b.key ≠ c.key := by rw [← y]; exact Ne.symm x
    rw [inter_comm (a.result w) (b.result w),add_comm ((law m).real (a.result w)) _]
    exact three_bounds _ (result_pair w (Ne.symm x)) (result_pair w t)
  exact three_bounds _ (result_pair w x) (result_pair w y)

end Bit
end FlagResolution.Phase
