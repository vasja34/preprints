module

public import HiddenDimension.Scale
public import HiddenDimension.Law
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThreeLevels
open Atoms FlagRanks Module MeasureTheory

def grid {R : Type} [Zero R] (a b c d e f : R) : Fin 3 → Fin 3 → R :=
  ![![a,b,c],![0,d,e],![0,0,f]]

def patterns : Fin 8 → Counts 3 :=
  ![grid 1 0 0 0 0 0, grid 0 0 0 1 0 0, grid 0 0 0 0 0 1,
    grid 0 1 0 1 0 0, grid 0 0 1 0 0 1, grid 0 0 0 0 1 1,
    grid 0 1 0 0 1 1, grid 0 2 0 0 1 1]

def dim (m : Counts 3) : ℕ := 2 * ∑ i, ∑ j, m i j

theorem legal_patterns (i : Fin 8) : Legal 2 (patterns i) ∧ 0 < dim (patterns i) := by
  fin_cases i <;> unfold Legal dim <;> decide +kernel

/-- The maximal cutoff can be tested on every integer count array. -/
theorem one_draw (m : Counts 3) (h : Legal 2 m) (hd : 0 < dim m) :
    8 * ((m 0 1:ℝ)/dim m - (m 1 1:ℝ)/dim m - (m 1 2:ℝ)/dim m) ≤
       if 8 ≤ dim m then (1:ℝ) else 0 := by
  have one := h.2 1
  have two := h.2 2
  have size : dim m = 2 * ∑ i, ∑ j, m i j := rfl
  simp only [Fin.sum_univ_three] at one two size
  have t := h.1 1 0 (by decide)
  have t1 := h.1 2 0 (by decide)
  have t2 := h.1 2 1 (by decide)
  have a : 8*((m 0 1:ℤ) - m 1 1 - m 1 2) ≤ dim m := by omega
  have pos : 0 < (dim m:ℝ) := by exact_mod_cast hd
  rw [← sub_div,← sub_div,← mul_div_assoc,div_le_iff₀ pos]
  split
  · rw [one_mul]
    exact_mod_cast a
  · rw [zero_mul]
    have b : 8*((m 0 1:ℤ) - m 1 1 - m 1 2) ≤ 0 := by omega
    exact_mod_cast b

noncomputable def entry (m : Counts 3) (i j : Fin 3) : ℝ := (m i j:ℝ) / dim m

theorem eight_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : Ω → Counts 3)
    (h : ∀ᵐ ω ∂μ, Legal 2 (m ω) ∧ 0 < dim (m ω))
    (hs : MeasurableSet {ω | 8 ≤ dim (m ω)})
    (hi : ∀ i j, Integrable (fun ω => entry (m ω) i j) μ) :
    8 * max ((∫ ω, entry (m ω) 0 1 ∂μ) - (∫ ω, entry (m ω) 1 1 ∂μ)
      - (∫ ω, entry (m ω) 1 2 ∂μ)) 0 ≤ μ.real {ω | 8 ≤ dim (m ω)} := by
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8),mul_zero]
  refine max_le ?_ ENNReal.toReal_nonneg
  have dif : Integrable (fun ω => entry (m ω) 0 1 - entry (m ω) 1 1) μ := (hi 0 1).sub (hi 1 1)
  rw [← integral_sub (hi 0 1) (hi 1 1),
    ← integral_sub dif (hi 1 2),← integral_const_mul,← integral_indicator_one hs]
  refine integral_mono_ae ((((hi 0 1).sub (hi 1 1)).sub (hi 1 2)).const_mul _)
    ((integrable_const (1:ℝ)).indicator hs) ?_
  filter_upwards [h] with ω hm
  have b := one_draw (m ω) hm.1 hm.2
  by_cases s : ω ∈ {ω | 8 ≤ dim (m ω)}
  · rw [Set.indicator_of_mem s]
    rwa [ite_eq_left (show 8 ≤ dim (m ω) from s)] at b
  · rw [Set.indicator_of_notMem s]
    rwa [ite_eq_right (show ¬8 ≤ dim (m ω) from s)] at b

end ThreeLevels
