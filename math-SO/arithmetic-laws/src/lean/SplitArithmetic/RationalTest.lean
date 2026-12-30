import SplitArithmetic.RationalActions

/-! The raw substitution acts on every nonempty input. One denominator
is free to vary in the rational test, and fixed to one in the integral test. -/
namespace SplitArithmetic.Flag
open Module
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℚ W]
  {P : ArrayZ ι} {q : Space ι →ₗ[ℚ] W} {T : End ℚ W}

theorem literal_preserves (h : literal P q T) : respects (rationalB P) q T := by
  obtain ⟨M,e,a⟩ := rational_action h
  exact induced ((rationals_commute _ _).mpr e) a

theorem unscale {a : ℚ} (v : a ≠ 0) (h : literal P q (a • T)) :
    respects (rationalB P) q T := by
  intro j x g
  have u := literal_preserves h j x g
  have e := (layer (rationalB P) q j).smul_mem a⁻¹ u
  rwa [LinearMap.smul_apply,inv_smul_smul₀ v] at e

variable [Nonempty ι]

theorem rational_test (s : Sheet P) (c : QuotientData (rationalB P) q) :
    respects (rationalB P) q T ↔ ∃ k : ℕ, 0 < k ∧ literal P q ((k:ℚ) • T) := by
  constructor
  · intro t
    obtain ⟨F,e,a⟩ := (lifting c).mp t
    obtain ⟨k,v,M,b⟩ := clear_denominators F
    refine ⟨k,v,signed_action (M:=M) s c ?_ ?_⟩
    · rw [← rationals_commute,b]
      exact e.smul_left _
    intro x
    rw [b, LinearMap.smul_apply, LinearMap.smul_apply,map_smul,a]
  rintro ⟨k,v,u⟩
  exact unscale (by positivity) u

theorem square_test [FiniteDimensional ℚ W] [Nontrivial W]
    (s : Sheet P) (c : QuotientData (rationalB P) q) {d : ℚ} (p : 0 < d) :
    (∃ (k : ℕ) (T : End ℚ W), 0 < k ∧ literal P q T ∧ negative ((k:ℚ)^2*d) T) ↔
    evenJumps (rationalB P) q := by
  constructor
  · rintro ⟨k,T,v,g,t⟩
    exact necessary (by positivity) (literal_preserves g) t
  intro e
  obtain ⟨F,g,t⟩ := (negative_criterion c p).mpr e
  obtain ⟨k,v,h⟩ := (rational_test s c).mp g
  refine ⟨k,_,v,h,fun x => ?_⟩
  simp only [LinearMap.smul_apply,map_smul,t x,smul_smul]
  congr 1
  ring

end SplitArithmetic.Flag
