module

public import Borrowing.MatchLoop
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Balanced comparison sorting gives exactly the numbered labels of the algorithm. -/
noncomputable section
namespace Borrowing
variable {n : ℕ}

def precedes (f : Fin n → ℝ) (i j : Fin n) : Bool :=
  decide (f j < f i ∨ f j = f i ∧ i ≤ j)

theorem precedes_trans (f : Fin n → ℝ) (i j k : Fin n) :
    precedes f i j = true → precedes f j k = true → precedes f i k = true := by
  simp only [precedes,decide_eq_true_eq]
  rintro (h|⟨h,h'⟩) (g|⟨g,g'⟩)
  · exact Or.inl (g.trans h)
  · exact Or.inl (g.trans_lt h)
  · exact Or.inl (g.trans_eq h)
  exact Or.inr ⟨g.trans h,h'.trans g'⟩

theorem precedes_total (f : Fin n → ℝ) (i j : Fin n) :
    (precedes f i j || precedes f j i) = true := by
  simp only [Bool.or_eq_true,precedes,decide_eq_true_eq]
  rcases lt_trichotomy (f j) (f i) with h|h|h
  · exact Or.inl (Or.inl h)
  · rcases le_total i j with hj|hj
    · exact Or.inl (Or.inr ⟨h,hj⟩)
    exact Or.inr (Or.inr ⟨h.symm,hj⟩)
  exact Or.inr (Or.inl h)

theorem precedes_antisymm (f : Fin n → ℝ) (i j : Fin n) :
    precedes f i j = true → precedes f j i = true → i = j := by
  simp only [precedes,decide_eq_true_eq]
  rintro (h|⟨h,h'⟩) (g|⟨g,g'⟩) <;> first | linarith | exact le_antisymm h' g'

theorem merge_labels (f : Fin n → ℝ) :
    (List.ofFn (id : Fin n → Fin n)).mergeSort (precedes f) =
      List.ofFn (Tuple.sortDesc f) := by
  refine List.Perm.eq_of_pairwise (fun i j _ _ => precedes_antisymm f i j)
    (List.pairwise_mergeSort (precedes_trans f) (precedes_total f) _) ?_ ?_
  · apply List.pairwise_ofFn.mpr
    intro i j h
    rw [precedes,decide_eq_true_eq]
    rcases (Tuple.antitone_sortDesc f h.le).lt_or_eq with ht|ht
    · exact Or.inl ht
    exact Or.inr ⟨ht,(stable_numbering f h ht.symm).le⟩
  exact (List.mergeSort_perm _ _).trans ((Tuple.sortDesc f).ofFn_comp_perm id).symm

end Borrowing
