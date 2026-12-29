module

public import HiddenDimension.Peel

@[expose] public section

namespace LastCut
open Finset

variable {n : ℕ}

structure Split (x : Grid n) (k : ℕ) (a : Fin k → Grid n) (w : Fin k → ℝ) : Prop where
  trees : ∀ i, Tree (a i)
  pos : ∀ i, 0 < w i
  cells : ∀ i j, ∑ s, w s * a s i j = x i j
  total : ∑ s, w s * volume (a s) = volume x
  price : (∑ s, if dyad n ≤ volume (a s) then w s * volume (a s) else 0) =
    dyad n * max (height x) 0

theorem Flow.decompose {x : Grid n} (f : Flow x) :
    ∃ (k : ℕ) (a : Fin k → Grid n) (w : Fin k → ℝ), Split x k a w ∧ k ≤ (active x).card := by
  induction hx : (active x).card using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    by_cases ne : x = 0
    · subst x
      refine ⟨0,Fin.elim0,Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0,?_,?_,?_⟩,Nat.zero_le _⟩
      · simp
      · simp [volume,row]
      · simp [height,jumps]
    obtain ⟨t,q,tree,p,g,l,v⟩ := f.peel ne
    rw [hx] at l
    obtain ⟨k,a,w,h,d⟩ := ih _ l g rfl
    let b : Fin (k+1) → Grid n := Fin.cons t a
    let u : Fin (k+1) → ℝ := Fin.cons q w
    refine ⟨k+1,b,u,⟨?_,?_,?_,?_,?_⟩,by omega⟩
    · intro i
      cases i using Fin.cases
      · exact tree
      · rename_i i
        simpa [b] using h.trees i
    · intro i
      cases i using Fin.cases
      · exact p
      · rename_i i
        simpa [u] using h.pos i
    · intro i j
      rw [Fin.sum_univ_succ]
      simp only [u,b,Fin.cons_zero,Fin.cons_succ,h.cells,rest]
      ring
    · rw [Fin.sum_univ_succ]
      simp only [u,b,Fin.cons_zero,Fin.cons_succ,h.total,volume_rest]
      ring
    · rw [Fin.sum_univ_succ]
      simp only [u,b,Fin.cons_zero,Fin.cons_succ,h.price]
      have z : (if dyad n ≤ volume t then q * volume t else 0) =
          q * (dyad n * max (height t) 0) := by
        rw [← tree.price,mul_ite,mul_zero]
      rw [z,v]
      ring

end LastCut
