-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
namespace ArithmeticProofFramework
variable {g : ℝ → ℝ}

theorem integrable_on_ioi_tendsto_at_top (anti : Antitone g) (int : IntegrableOn g (Ioi 0)) (a : ℝ) :
    IntegrableOn g (Ioi a) := by
  have is_open_mem_target : IntegrableOn g (Icc a 0) := (anti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine (is_open_mem_target.union int).mono_set fun x hx => ?_
  exact (le_or_gt x 0).imp (fun h => ⟨le_of_lt hx, h⟩) id

theorem integrable_on_gt_ioi_tendsto_at_top (anti : Antitone g) (int : IntegrableOn g (Ioi 0)) (s : ℝ) :
    IntegrableOn (fun r => g (r + s)) (Ioi 0) := by
  have := ((measurePreserving_add_right volume s).integrableOn_comp_preimage
    (measurableEmbedding_addRight s)).2 (integrable_on_ioi_tendsto_at_top anti int s)
  rwa [preimage_add_const_Ioi, sub_self] at this

theorem tendsto_at_top_cat0_geometry (anti : Antitone g) (pos : ∀ r, 0 ≤ g r) (int : IntegrableOn g (Ioi 0)) :
    Tendsto g atTop (𝓝 0) := by
  have lim := tendsto_atTop_ciInf anti ⟨0, forall_mem_range.2 pos⟩
  have hIntegrableAtFilterEqIoiMemAtTop : IntegrableAtFilter g atTop := ⟨_, Ioi_mem_atTop 0, int⟩
  refine hIntegrableAtFilterEqIoiMemAtTop.eq_zero_of_tendsto (fun s hs => ?_) lim ▸ lim
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
  exact measure_mono_top (s₁ := Ici a) ha Real.volume_Ici

end ArithmeticProofFramework
