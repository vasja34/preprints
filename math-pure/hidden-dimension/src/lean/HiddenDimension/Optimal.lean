module

public import HiddenDimension.Attainment

@[expose] public section

namespace ThreeLevels
open Atoms FlagRanks Module

abbrev Chain (K : Type) [Field K] :=
  ∀ t : Fin 8, ℕ → Submodule K (Space K (patterns t))

/-- The same weight function is used at all nine cells. The cost is measured
    by the dimensions of the actual ambient spaces built over K. -/
theorem eight_upper (K : Type) [Field K] {a b c d e f : ℝ} (h : Fits a b c d e f) :
    ∃ (p : Fin 8 → ℝ) (A B C : Chain K),
      (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
      (∀ t, 0 < finrank K (Space K (patterns t)) ∧ Exact 3 (A t) (B t) (C t)) ∧
      (∀ i j : Fin 3, ∑ t, p t * ((cell (table (A t) (B t) (C t)) i j : ℝ) /
          finrank K (Space K (patterns t))) = grid a b c d e f i j) ∧
      (∑ t, if 8 ≤ finrank K (Space K (patterns t)) then p t else 0) = 8*max (b-d-e) 0 := by
  choose A B C cert using (fun t => realize K (patterns t) (legal_patterns t).1)
  have link (t : Fin 8) : finrank K (Space K (patterns t)) = dim (patterns t) :=
    size K (patterns t)
  refine ⟨prob a b c d e f,A,B,C,positive h,total h,?_,?_,?_⟩
  · intro t
    rw [link]
    exact ⟨(legal_patterns t).2,(cert t).1⟩
  · intro i j
    rw [← formula a b c d e f i j]
    apply Finset.sum_congr rfl
    intro t _
    have pos : (dim (patterns t):ℝ) ≠ 0 := by exact_mod_cast (legal_patterns t).2.ne'
    rw [link,(cert t).2.2 i j,Int.cast_natCast]
    unfold prob
    rw [mul_comm _ (intensity _ _ _ _ _ _ _),mul_assoc,mul_div_cancel₀ _ pos]
  · simp_rw [link]
    exact cost a b c d e f

end ThreeLevels
