module

public import CopulaIntervals.Envelope
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Crossing

variable {ι Ω : Type}

/-- A set of feasible assignments restricted to one equation. A variable can be
    fixed at zero. Otherwise it must take the value one somewhere. -/
structure UnitFamily (E : Finset ι) (w : Ω → ι → ℝ) : Prop where
  pos : ∀ p i, i ∈ E → 0 ≤ w p i
  total : ∀ p, ∑ i ∈ E, w p i = 1
  active : ∀ i ∈ E, (∀ p, w p i = 0) ∨ (∃ p, w p i = 1)

def Tight (x : Ω → ℝ) : Prop :=
  (∀ p, 0 ≤ x p ∧ x p ≤ 1) ∧
  ((∀ p, x p = 0) ∨ ∃ p, x p = 1) ∧
  ((∀ p, x p = 1) ∨ ∃ p, x p = 0)

variable {E : Finset ι} {w : Ω → ι → ℝ}

theorem activates (fam : UnitFamily E w) {S : Finset ι} (sub : S ⊆ E) :
    (∀ p, 0 ≤ ∑ i ∈ S, w p i ∧ ∑ i ∈ S, w p i ≤ 1) ∧
    ((∀ p, ∑ i ∈ S, w p i = 0) ∨ ∃ p, ∑ i ∈ S, w p i = 1) := by
  have bounds (p : Ω) : 0 ≤ ∑ i ∈ S, w p i ∧ ∑ i ∈ S, w p i ≤ 1 := by
    constructor
    · exact Finset.sum_nonneg (fun i hi => fam.pos p i (sub hi))
    · rw [← fam.total p]
      exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => fam.pos p i hi)
  refine ⟨bounds,?_⟩
  by_cases h : ∃ i ∈ S, ∃ p, w p i = 1
  · obtain ⟨i,hi,p,eq⟩ := h
    refine Or.inr ⟨p,le_antisymm (bounds p).2 ?_⟩
    rw [← eq]
    exact Finset.single_le_sum (fun j hj => fam.pos p j (sub hj)) hi
  · left
    intro p
    refine Finset.sum_eq_zero fun i hi => ?_
    exact (fam.active i (sub hi)).resolve_right (fun e => h ⟨i,hi,e⟩) p

variable [DecidableEq ι]

theorem subsum_extrema (fam : UnitFamily E w) {S : Finset ι} (sub : S ⊆ E) :
    Tight (fun p => ∑ i ∈ S, w p i) := by
  have first := activates fam sub
  refine ⟨first.1,first.2,?_⟩
  have cover (p : Ω) : ∑ i ∈ E \ S, w p i + ∑ i ∈ S, w p i = 1 :=
    (Finset.sum_sdiff sub).trans (fam.total p)
  rcases (activates fam (show E \ S ⊆ E from Finset.sdiff_subset)).2 with a|⟨p,hp⟩
  · exact Or.inl fun p => by linarith [cover p,a p]
  · exact Or.inr ⟨p,by linarith [cover p]⟩

/-- The incident split contains its own slot. Subtract the known background one. -/
theorem split_extrema (fam : UnitFamily E w) {S : Finset ι} (sub : S ⊆ E)
    {j : ι} (self : j ∈ S) :
    Tight (fun p => (∑ i ∈ S, w p i) + (1 - w p j) - 1) := by
  have eq : (fun p => (∑ i ∈ S, w p i) + (1 - w p j) - 1) =
      (fun p => ∑ i ∈ S.erase j, w p i) := by
    funext p
    linarith [Finset.add_sum_erase S (w p) self]
  rw [eq]
  exact subsum_extrema fam (Finset.Subset.trans (Finset.erase_subset j S) sub)

/-- A last edge uses all remaining weights as its signal. The residual
    contribution is a subsum of the full equation, including the omitted edge. -/
theorem last_extrema (fam : UnitFamily E w) {S : Finset ι} (sub : S ⊆ E)
    {j : ι} (last : j ∈ E) (missing : j ∉ S) :
    Tight (fun p => (∑ i ∈ S, w p i) + w p j) := by
  have eq : (fun p => (∑ i ∈ S, w p i) + w p j) =
      (fun p => ∑ i ∈ insert j S, w p i) := by
    funext p
    rw [Finset.sum_insert missing,add_comm]
  rw [eq]
  exact subsum_extrema fam (Finset.insert_subset last sub)

end Crossing
