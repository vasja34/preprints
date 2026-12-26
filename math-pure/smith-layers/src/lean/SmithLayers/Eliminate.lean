module

public import SmithLayers.Bridge
@[expose] public section
namespace SmithLayers
open Finset

theorem alternating (e n : ℕ) :
    (∑ k ∈ range (n+1), ((-1)^k * (e+1).choose k : ℤ)) = (-1)^n * e.choose n :=
  Int.alternating_sum_range_choose_eq_choose

theorem heavy_zero (e n : ℕ) (h : e < n) :
    (∑ k ∈ range (n+1), ((-1)^k * (e+1).choose k : ℤ)) = 0 := by
  rw [alternating,Nat.choose_eq_zero_of_lt h]
  simp

theorem omitted (n d : ℕ) (h : d ≤ n+1) :
    (2*(n+1)-d-1).choose n = (n+(n+1-d)).choose (n+1-d) := by
  rw [show 2*(n+1)-d-1=n+(n+1-d) by omega,Nat.choose_symm_add]

/-- The nonempty subset pivots act faithfully even on torsion coefficients. -/
theorem light_unique {G : Type*} [AddCommGroup G] (n : ℕ) (X : Mask → G)
    (empty : X ∅ = 0) (h : ∀ T : Mask, T.card ≤ n → T.Nonempty →
      ∑ U ∈ T.powerset, X U = 0) (T : Mask) (t : T.card ≤ n) : X T = 0 := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|e
    · rwa [e]
    rw [← h T t e]
    symm
    apply sum_eq_single_of_mem _ (mem_powerset.mpr (Subset.refl _))
    intro U u b
    have a := mem_powerset.mp u
    exact ih U ⟨a,fun g => b (Subset.antisymm a g)⟩ ((card_le_card a).trans t)
end SmithLayers
