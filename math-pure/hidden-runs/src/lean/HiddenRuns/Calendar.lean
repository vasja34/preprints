module

public import HiddenRuns.Chart

@[expose] public section
noncomputable section
namespace HiddenRuns


def stamps (p dates : Finset ℤ) := dates.filter fun i => ∀ j ∈ p, i+j ∈ dates

theorem complete_iff {p D : Finset ℤ} (a : 0 ∈ p) (i : ℤ) :
    i ∈ stamps p D ↔ ∀ j ∈ p, i+j ∈ D := by
  simp only [stamps,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨by simpa using h 0 a,h⟩⟩

theorem more_dates {D E : Finset ℤ} (p : Finset ℤ) (de : D ⊆ E) :
    stamps p D ⊆ stamps p E := by
  intro i h
  obtain ⟨a,b⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨de a,fun j hj => de (b j hj)⟩

theorem recode_criterion {p D : Finset ℤ} (p0 : 0 ∈ p) :
    stamps p D = ∅ ↔ ∀ i : ℤ, ∃ j ∈ p, i+j ∉ D := by
  simp only [← Finset.not_nonempty_iff_eq_empty,Finset.Nonempty,complete_iff p0]
  push Not
  rfl

theorem occurrence_bound (p D : Finset ℤ) (i : ℤ) :
    ((stamps p D).filter fun b => i-b ∈ p).card ≤ p.card := by
  apply Finset.card_le_card_of_injOn (fun b => i-b)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  intro a _ b _ h
  dsimp at h
  omega

end HiddenRuns
