module

public import FlagResolution.HardQuery

/-! # Exact asymptotic uniform error of the independent phase construction -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Filter Set Topology

def uniformError (K : Type) [Field K] (D : ℕ) := if h : 6 ≤ D then
    sSup (Set.range fun i => |(sampler K (bins_pos h)).mean i - flat Q i|) else 0

variable (K : Type) [Field K]

theorem uniform_bracket {D : ℕ} (h : 6 ≤ D) :
    attainedError K D ≤ uniformError K D ∧ uniformError K D ≤ upper D := by
  have p := (upper_fit h K (show (0:ℝ) ≤ 1 by norm_num)).error
  let f (i : Query) := |(sampler K (bins_pos h)).mean i - flat Q i|
  have b : upper D ∈ upperBounds (range f) := by
    rintro _ ⟨i,rfl⟩
    exact p i
  rw [attainedError,uniformError,dite_eq_left h,dite_eq_left h]
  exact ⟨(le_abs_self _).trans (le_csSup (show BddAbove (range f) from ⟨_,b⟩)
    (mem_range_self (f := f) (hard (bins D)))),
    csSup_le ⟨_,mem_range_self (f := f) (.C 0)⟩ b⟩

theorem uniform_limit :
    Tendsto (fun D : ℕ => (D:ℝ)^2 * uniformError K D) atTop (𝓝 (4*peak/3)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (attained_limit K) upper_limit ?_ ?_
  · filter_upwards [eventually_ge_atTop 6] with D h
    exact mul_le_mul_of_nonneg_left (uniform_bracket K h).1 (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop 6] with D h
    exact mul_le_mul_of_nonneg_left (uniform_bracket K h).2 (sq_nonneg _)

end FlagResolution.Phase
