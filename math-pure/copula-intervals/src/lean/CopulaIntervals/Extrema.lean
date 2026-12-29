module

public import CopulaIntervals.Ranges

@[expose] public section

namespace OrderFiftyFour
open Prefix

theorem extrema {ps : List Pair} (h : ps ≠ []) (i j : ℕ) :
    (∀ p ∈ ps, (limits i j ps).1 ≤ mass p i j ∧ mass p i j ≤ (limits i j ps).2) ∧
    (∃ p ∈ ps, mass p i j = (limits i j ps).1) ∧
    (∃ p ∈ ps, mass p i j = (limits i j ps).2) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    by_cases empty : ps = []
    · subst ps
      simp [limits]
    obtain ⟨bounds,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := ih empty
    have ne := List.isEmpty_eq_false_iff.mpr empty
    rw [limits]
    simp only [ne,Bool.false_eq_true,ite_false]
    constructor
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|tail
      · exact ⟨min_le_left _ _,le_max_left _ _⟩
      · have t := bounds w tail
        exact ⟨(min_le_right _ _).trans t.1,t.2.trans (le_max_right _ _)⟩
    constructor
    · rcases min_choice (mass p i j) (limits i j ps).1 with e|e
      · exact ⟨p,List.mem_cons_self,e.symm⟩
      · exact ⟨u,List.mem_cons_of_mem p hu,eu.trans e.symm⟩
    · rcases max_choice (mass p i j) (limits i j ps).2 with e|e
      · exact ⟨p,List.mem_cons_self,e.symm⟩
      · exact ⟨v,List.mem_cons_of_mem p hv,ev.trans e.symm⟩

theorem endpoints_exact {i j : ℕ} (hi : i ≤ 54) (hj : j ≤ 54) :
    ((limits i j plans).1 : ℤ) = 2*low i j ∧ ((limits i j plans).2 : ℤ) = 2*high i j ∧
    high i j ≤ low i j+1 := by
  have g := on_grid hi hj
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at g
  unfold low high
  omega

theorem integer_limits {i j : ℕ} (hi : i ≤ 54) (hj : j ≤ 54) :
    (∀ p ∈ plans, 2*low i j ≤ (mass p i j:ℤ) ∧ (mass p i j:ℤ) ≤ 2*high i j) ∧
    (∃ p ∈ plans, (mass p i j:ℤ) = 2*low i j) ∧
    (∃ p ∈ plans, (mass p i j:ℤ) = 2*high i j) := by
  have eq := endpoints_exact hi hj
  obtain ⟨t,⟨u,hu,x⟩,⟨v,hv,y⟩⟩ := extrema (show plans ≠ [] by intro h; have a:=size; rw [h] at a; contradiction) i j
  rw [← eq.1,← eq.2.1]
  exact ⟨fun p hp => by exact_mod_cast t p hp,⟨u,hu,by exact_mod_cast x⟩,⟨v,hv,by exact_mod_cast y⟩⟩

end OrderFiftyFour
