module

public import HiddenDimension.Three
public import HiddenDimension.Means

@[expose] public section

namespace ThreeLevels
open Atoms FlagRanks Module MeasureTheory
attribute [local instance] Draw.field Draw.group Draw.space Draw.finite

noncomputable def raw (w : Draw) (i j : Fin 3) : ℤ := cell (table w.A w.B w.C) i j
noncomputable def units (w : Draw) : Counts 3 := fun i j => (raw w i j).toNat
noncomputable def mixed (w : Draw) (i j : Fin 3) : ℝ := (raw w i j:ℝ) / w.dim

theorem counts_of_draw {w : Draw} (h : Exact 3 w.A w.B w.C) :
    Legal 2 (units w) ∧ dim (units w) = w.dim ∧ ∀ i j, entry (units w) i j = mixed w i j := by
  have eq (i j : Fin 3) : raw w i j = (units w i j : ℤ) :=
    (Int.toNat_of_nonneg (cell_nonnegative h i j)).symm
  have z := total_mass h
  rw [← Fin.sum_univ_eq_sum_range] at z
  simp_rw [← Fin.sum_univ_eq_sum_range] at z
  change 2*(∑ i, ∑ j, raw w i j) = (w.dim:ℤ) at z
  simp_rw [eq] at z
  have e : dim (units w) = w.dim := by unfold dim; exact_mod_cast z
  refine ⟨required (units w) h eq,e,?_⟩
  intro i j
  unfold entry mixed
  rw [e,eq,Int.cast_natCast]

theorem arbitrary_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (run : Ω → Draw) (h : Inputs μ run 3)
    (hs : MeasurableSet {ω | 8 ≤ (run ω).dim})
    (hi : ∀ i j, Integrable (fun ω => mixed (run ω) i j) μ) :
    8 * max ((∫ ω, mixed (run ω) 0 1 ∂μ) - (∫ ω, mixed (run ω) 1 1 ∂μ)
      - (∫ ω, mixed (run ω) 1 2 ∂μ)) 0 ≤ μ.real {ω | 8 ≤ (run ω).dim} := by
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8),mul_zero]
  refine max_le ?_ ENNReal.toReal_nonneg
  have dif : Integrable (fun ω => mixed (run ω) 0 1 - mixed (run ω) 1 1) μ :=
    (hi 0 1).sub (hi 1 1)
  rw [← integral_sub (hi 0 1) (hi 1 1),← integral_sub dif (hi 1 2),
      ← integral_const_mul,← integral_indicator_one hs]
  refine integral_mono_ae ((dif.sub (hi 1 2)).const_mul _)
    ((integrable_const (1:ℝ)).indicator hs) ?_
  filter_upwards [exact_ae h] with ω hm
  obtain ⟨l,d,m⟩ := counts_of_draw hm
  have hd : 0 < dim (units (run ω)) := d.symm ▸ (run ω).pos
  have v := one_draw _ l hd
  change 8 * (entry (units (run ω)) 0 1 - entry (units (run ω)) 1 1 -
      entry (units (run ω)) 1 2) ≤ if 8 ≤ dim (units (run ω)) then (1:ℝ) else 0 at v
  rw [m,m,m,d] at v
  by_cases s : ω ∈ {ω | 8 ≤ (run ω).dim}
  · rw [Set.indicator_of_mem s]
    rwa [ite_eq_left (show 8 ≤ (run ω).dim from s)] at v
  · rw [Set.indicator_of_notMem s]
    rwa [ite_eq_right (show ¬ 8 ≤ (run ω).dim from s)] at v

end ThreeLevels
