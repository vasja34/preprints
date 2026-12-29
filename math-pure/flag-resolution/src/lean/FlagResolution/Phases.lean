module

public import FlagResolution.Rounding
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Bernoulli indicators from a single random phase in each cell -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Set Scores

def unit : Measure ℝ := volume.restrict (Icc 0 1)

instance unit_prob : IsProbabilityMeasure unit := by
  constructor
  simp [unit, Real.volume_Icc]

abbrev Space (m : ℕ) := Fin m → ℝ
def law (m : ℕ) : Measure (Space m) := Measure.pi fun _ => unit

instance prob (m : ℕ) : IsProbabilityMeasure (law m) := by unfold law; infer_instance

variable {m : ℕ}

theorem coordinate (j : Fin m) :
    MeasurePreserving (fun u : Space m => u j) (law m) unit :=
  measurePreserving_eval (fun _ => unit) j

theorem good (m : ℕ) : ∀ᵐ u ∂law m, valid u := by
  have v : ∀ᵐ t ∂unit, t ∈ Ioo (0:ℝ) 1 := by
    rw [unit,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  unfold valid
  exact ae_all_iff.mpr fun j => (coordinate j).quasiMeasurePreserving.ae v

theorem low_length {x : ℝ} (p : x ∈ Icc (0:ℝ) 1) : unit.real (Iic x) = x := by
  have e : Iic x ∩ Icc 0 1 = Icc 0 x := by
    ext a
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans p.2⟩⟩
  rw [Measure.real_def,unit,Measure.restrict_apply measurableSet_Iic,e,Real.volume_Icc,
    sub_zero,ENNReal.toReal_ofReal p.1]

theorem high_length {x : ℝ} (p : x ∈ Icc (0:ℝ) 1) : unit.real (Ici x) = 1-x := by
  have e : Ici x ∩ Icc 0 1 = Icc x 1 := by
    ext a
    simp only [mem_inter_iff,mem_Ici,mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,p.1.trans h.1,h.2⟩⟩
  rw [Measure.real_def,unit,Measure.restrict_apply measurableSet_Ici,e,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.2)]

theorem two_coords {i j : Fin m} (h : i ≠ j) (s t : Set ℝ) :
    (law m).real ({u | u i ∈ s} ∩ {u | u j ∈ t}) = unit.real s * unit.real t := by
  let f := fun z : Fin m => if z = i then s else t
  have e : ({u : Space m | u i ∈ s} ∩ {u | u j ∈ t}) =
      (↑({i,j} : Finset (Fin m)) : Set (Fin m)).pi f := by
    ext u
    simp [f,h.symm]
  rw [e,Measure.real_def,law,Measure.pi_pi_finset]
  simp [f,h,h.symm,ENNReal.toReal_mul,Measure.real_def]

structure Bit (m : ℕ) where
  j : Fin m
  a : ℝ
  x : ℝ
  part_ok : x ∈ Icc (0:ℝ) 1

namespace Bit

def side (b : Bit m) := if b.a ≤ 0 then Iic b.x else Ici b.x
def key (b : Bit m) := (b.j,decide (b.a ≤ 0))
def event (b : Bit m) := {u : Space m | u b.j ∈ b.side}

theorem side_meas (b : Bit m) : MeasurableSet b.side := by
  unfold side
  split
  · exact measurableSet_Iic
  · exact measurableSet_Ici

theorem meas (b : Bit m) : MeasurableSet b.event := (measurable_pi_apply _) b.side_meas

theorem probability (b : Bit m) : (law m).real b.event = unit.real b.side :=
  congrArg ENNReal.toReal ((coordinate b.j).measure_preimage b.side_meas.nullMeasurableSet)

theorem mean (b : Bit m) : (law m).real b.event = chance b.a b.x := by
  rw [b.probability,side,chance]
  split
  · exact low_length b.part_ok
  · exact high_length b.part_ok

def val (b : Bit m) (u : Space m) : ℝ := b.event.indicator 1 u

theorem val_eq (b : Bit m) (u : Space m) : b.val u = (hit b.a b.x (u b.j):ℝ) := by
  by_cases h : b.a ≤ 0 <;> simp [val,Set.indicator_apply,event,side,hit,h]

theorem int (b : Bit m) : Integrable b.val (law m) := (integrable_const _).indicator b.meas

theorem integral (b : Bit m) : (∫ u, b.val u ∂law m) = chance b.a b.x := by
  unfold val
  rw [integral_indicator_one b.meas,b.mean]

end Bit
end FlagResolution.Phase
