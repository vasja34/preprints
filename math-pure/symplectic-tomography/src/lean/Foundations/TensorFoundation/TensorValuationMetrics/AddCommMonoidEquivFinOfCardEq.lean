-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.SubMove

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset


section
variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β] {P : α → Prop} {Q : β → Prop}
lemma AddCommMonoidCondition.subring_linear_map {ι : Type} [Fintype ι] (t : ι → α) (h : ∀ i, P (t i)) {r F}
    (hr : Fintype.card ι = r) (hF : F = ∑ i, t i) : AddCommMonoidCondition P r F :=
  ⟨fun i => t ((Fintype.equivFinOfCardEq hr).symm i), fun _ => h _, by
    rw [hF, Equiv.sum_comp]⟩
lemma AddCommMonoidCondition.add {r s F G} (h : AddCommMonoidCondition P r F) (h' : AddCommMonoidCondition P s G) : AddCommMonoidCondition P (r + s) (F + G) := by
  obtain ⟨t, ht, rfl⟩ := h; obtain ⟨u, hu, rfl⟩ := h'
  exact AddCommMonoidCondition.subring_linear_map (Sum.elim t u) (by rintro (i | i); exacts [ht i, hu i]) (by simp) (by simp)
end

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : DerivationConstLinOrdCases K V → ℝ}

end MulUnusedSectionVarsTheory
