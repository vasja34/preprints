import Observations.Spectrum

/-! Equality of all the positive repetition answers, including the empty profile. -/
namespace Observations.Signed
open Term Form Run

theorem length_mirror (x : Term) : lengthOf (mirror x) = lengthOf x := by
  have h := length_action b x
  change lengthOf (mirror x) = 1 * lengthOf x at h
  rwa [Nat.one_mul] at h

theorem length_orient (d e : Term) :
    lengthOf d = lengthOf e ↔ d ≃ₛ e ∨ d ≃ₛ mirror e := by
  constructor
  · intro h
    let t := normal d
    let u := normal e
    have shape (i j : Form) (eq : formLength i = formLength j) :
        showForm i = showForm j ∨ showForm i = mirror (showForm j) := by
      cases i <;> cases j <;> simp only [formLength] at eq
      · exact Or.inl rfl
      · exact False.elim ((Nat.ne_of_gt (size_positive _)) eq.symm)
      · exact False.elim ((Nat.ne_of_gt (size_positive _)) eq.symm)
      · exact False.elim ((Nat.ne_of_gt (size_positive _)) eq)
      · rw [run_unique eq]; exact Or.inl rfl
      · rw [run_unique eq]; exact Or.inr (mirror_run b _).symm
      · exact False.elim ((Nat.ne_of_gt (size_positive _)) eq)
      · rw [run_unique eq]; exact Or.inr (mirror_run a _).symm
      · rw [run_unique eq]; exact Or.inl rfl
    rcases shape t u h with same | rev
    · exact .inl ((reduces d).trans (same.symm ▸ (reduces e).symm : showForm t ≃ₛ e))
    · have n : showForm t ≃ₛ mirror e := by rw [rev]; exact mirror_congr (reduces e).symm
      exact .inr ((reduces d).trans n)
  · rintro (same|rev)
    · exact length_congr same
    · exact (length_congr rev).trans (length_mirror e)

theorem same_lengths (d e : Term) :
    (∀ h, Success d h ↔ Success e h) ↔ lengthOf d = lengthOf e := by
  have divide (u v : Term) (h : ∀ i, Success v i → Success u i) : lengthOf u ∣ lengthOf v := by
    by_cases hv : v ≃ₛ c
    · rw [(length_zero _).mpr hv]; exact Nat.dvd_zero _
    · exact ((success_iff _ _).mp (h _ (first_success hv).1)).2
  constructor
  · intro h
    exact Nat.dvd_antisymm (divide d e (fun i => (h i).mpr)) (divide e d (fun i => (h i).mp))
  · intro h i
    rw [success_iff,success_iff,h]

theorem every_profile (d e : Term) :
    (∀ h, Success d h ↔ Success e h) ↔ d ≃ₛ e ∨ d ≃ₛ mirror e :=
  (same_lengths d e).trans (length_orient d e)

end Observations.Signed
