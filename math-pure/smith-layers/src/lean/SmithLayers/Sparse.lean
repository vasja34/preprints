module

public import SmithLayers.LocalWork
public import SmithLayers.EntrySize

@[expose] public section

noncomputable section
namespace SmithLayers.Sparse

open SmithLayers.Measure SmithLayers.Local SmithLayers.Observer Finset
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J] (p : Nat.Primes)

theorem support {I : Type} [Fintype I] (A : Matrix J ((I ⊕ J) ⊕ J) ℤ) (j : J)
    (e : ∀ k, A j k = (if k = Sum.inl (Sum.inr j) then (1:ℤ) else 0) +
      (if k = Sum.inr j then (p.val:ℤ) else 0)) :
    (Finset.univ.filter (fun k => A j k ≠ 0)).card = 2 := by
  have a : (Finset.univ.filter (fun k => A j k ≠ 0)) = {Sum.inl (Sum.inr j), Sum.inr j} := by
    ext k
    rcases k with (i|j')|j'
    · simp [e]
    · simp [e]
    simp only [mem_filter,mem_univ,true_and,e,mem_insert,mem_singleton]
    by_cases b : j' = j <;> simp [b,p.property.ne_zero]
  rw [a,card_pair (by simp)]

def per (X : Presentation J) (j : J) :=
  let A := Matrix.fromCols (Presentation.divide p X).out (mulId J (p.val : ℤ))
  (univ.filter (fun k => A j k ≠ 0)).card

def absPer {D : AbsoluteShtuka.Laws.Data} (X : Input D J) (j : J) :=
  let A := Matrix.fromCols (advance p X).out (disk p J)
  (univ.filter (fun k => A j k ≠ 0)).card

theorem local_nonzeros (X Y : Presentation J) (n : ℕ) :
    (∑ i ∈ range (n-2), ∑ j : J,
       (per p (Presentation.request p X Y i true) j +
        per p (Presentation.request p X Y i false) j)) = 4 * Fintype.card J * (n-2) := by
  have a (Z : Presentation J) (j : J) : per p Z j = 2 :=
    support p _ j (by
      intro k
      refine (Presentation.two_places p Z j k).trans ?_
      split_ifs <;> first | rfl | exact False.elim (by solve_by_elim))
  simp only [a,sum_const,card_range,card_univ,smul_eq_mul]
  ring

theorem abs_nonzeros {D : AbsoluteShtuka.Laws.Data} (X Y : Input D J) (n : ℕ) :
    (∑ i ∈ range (n-2), ∑ j : J,
       (absPer p (request p X Y i true) j + absPer p (request p X Y i false) j)) =
        4 * Fintype.card J * (n-2) := by
  have a (Z : Input D J) (j : J) : absPer p Z j = 2 :=
    support p _ j (by
      intro k
      refine (two_places p Z j k).trans ?_
      split_ifs <;> first | rfl | exact False.elim (by solve_by_elim))
  simp only [a,sum_const,card_range,card_univ,smul_eq_mul]
  ring

end SmithLayers.Sparse
