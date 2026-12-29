module

public import FlagResolution.Stack
public import FlagResolution.Adaptive
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # One choice of dimension per sample, shared by all the readings -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Finset Scores

def die (n : ℕ) : Measure (Fin (n+1)) :=
    ((n:ENNReal)+1)⁻¹ • Measure.count

instance die_prob (n : ℕ) : IsProbabilityMeasure (die n) where
  measure_univ := by
    simp [die,Measure.count_univ,ENat.card_eq_coe_fintype_card,
      ENNReal.inv_mul_cancel]

def armValue (j : ℕ) (q : Query) (w : ℝ × Stream) := value w.1 q (w.2 j)

theorem arm_meas (j : ℕ) (q : Query) : Measurable (armValue j q) :=
  meas_value (m := resolution j) (X := ℝ × Stream) (U := fun w => w.2 j)
    measurable_fst ((measurable_pi_apply j).comp measurable_snd) q

theorem arm_mean (j : ℕ) (q : Query) (K : Type) [Field K] :
    (∫ w, armValue j q w ∂radial.prod product) = (sampler K (resolution_pos j)).mean q := by
  have h : Integrable (armValue j q) (radial.prod product) :=
    unit_int (arm_meas j q).aemeasurable
      (fun w => value_unit (resolution_pos _) w.1 q (w.2 j))
  rw [integral_prod _ h,mean]
  apply integral_congr_ae
  filter_upwards with r
  have p : MeasurePreserving (fun w : Stream => w j) product (law (resolution j)) :=
    measurePreserving_eval_infinitePi (fun k => law (resolution k)) j
  have e := integral_map (μ := product) p.measurable.aemeasurable
    (f := value r q) ((meas_value measurable_const measurable_id q).aestronglyMeasurable)
  rw [p.map_eq] at e
  exact e.symm

def mixedValue (u n : ℕ) (q : Query) (w : Fin (n+1) × ℝ × Stream) :=
    armValue (u+w.1.val) q w.2

theorem mixed_int (u n : ℕ) (q : Query) :
    Integrable (mixedValue u n q) ((die n).prod (radial.prod product)) := by
  have p : Measurable (mixedValue u n q) :=
    measurable_from_prod_countable_right (f := mixedValue u n q)
      (fun j => arm_meas (u+j.val) q)
  exact unit_int p.aemeasurable (fun w =>
    value_unit (resolution_pos (u+w.1.val)) w.2.1 q (w.2.2 (u+w.1.val)))

def blend (K : Type) [Field K] (u n : ℕ) : Law where
  Ω := Fin (n+1) × ℝ × Stream
  μ := (die n).prod (radial.prod product)
  run w := Poly.draw K (Nat.mul_pos (by decide : 0 < 2) (resolution_pos (u+w.1.val)))
    (train w.2.1 (w.2.2 (u+w.1.val)))
  size := by
    simp_rw [Poly.draw_dim]
    exact (measurable_of_countable (f := fun j : Fin (n+1) => 2*resolution (u+j.val))).comp
      measurable_fst
  records q := by simp_rw [Poly.read]; exact mixed_int u n q

theorem blend_mean (K : Type) [Field K] (u n : ℕ) (q : Query) :
    (blend K u n).mean q = ((n:ℝ)+1)⁻¹ *
      ∑ i ∈ range (n+1), (sampler K (resolution_pos (u+i))).mean q := by
  simp only [Law.mean,blend,Poly.read]
  change (∫ w, mixedValue u n q w ∂(die n).prod (radial.prod product)) = _
  rw [integral_prod _ (mixed_int u n q),die,integral_smul_measure,integral_count]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
    ENNReal.toReal_natCast,ENNReal.toReal_one,smul_eq_mul,mixedValue,arm_mean _ _ K]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => (sampler K (resolution_pos (u+i))).mean q) _

end FlagResolution.Phase
