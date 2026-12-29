module

public import FlagResolution.Queries
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Linear operations with prescribed means and dimension tails -/

@[expose] public section
noncomputable section
namespace FlagResolution
open MeasureTheory

/-- A score on draws and its computed mean. -/
structure Report (P : Law) (f : Draw → ℝ) (a : ℝ) : Prop where
  int : Integrable (fun w => f (P.run w)) P.μ
  value : (∫ w, f (P.run w) ∂P.μ) = a

namespace Report
variable {P : Law} {f g : Draw → ℝ} {a b : ℝ}

theorem read (P : Law) (i : Query) : Report P (fun w => w.read i) (P.mean i) :=
  ⟨P.records i,rfl⟩

theorem const (P : Law) (a : ℝ) : Report P (fun _ => a) a :=
  ⟨integrable_const _, by simp⟩

theorem add (x : Report P f a) (y : Report P g b) :
    Report P (fun w => f w + g w) (a+b) :=
  ⟨x.int.add y.int, by rw [integral_add x.int y.int,x.value,y.value]⟩

theorem sub (x : Report P f a) (y : Report P g b) :
    Report P (fun w => f w - g w) (a-b) :=
  ⟨x.int.sub y.int, by rw [integral_sub x.int y.int,x.value,y.value]⟩

theorem mul (x : Report P f a) (c : ℝ) :
    Report P (fun w => c * f w) (c*a) :=
  ⟨x.int.const_mul c, by rw [integral_const_mul,x.value]⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Draw → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ s, Report P (F i) (A i)) :
    Report P (fun w => ∑ i ∈ s, F i w) (∑ i ∈ s, A i) := by
  have j := fun i hi => (h i hi).int
  refine ⟨integrable_finsetSum _ j, ?_⟩
  rw [integral_finsetSum _ j]
  exact Finset.sum_congr rfl fun i hi => (h i hi).value

theorem mono (x : Report P f a) (y : Report P g b) (h : ∀ w, f w ≤ g w) : a ≤ b := by
  rw [← x.value,← y.value]
  exact integral_mono x.int y.int fun _ => h _

theorem tail (x : Report P f a) (d : ℕ)
    (h : ∀ w, f w ≤ if d ≤ w.dim then 1 else 0) : a ≤ P.tail d := by
  have hs : MeasurableSet {ω | d ≤ (P.run ω).dim} :=
    measurableSet_le measurable_const P.size
  rw [← x.value,Law.tail,← integral_indicator_one hs]
  apply integral_mono x.int ((integrable_const _).indicator hs)
  intro ω
  change f (P.run ω) ≤ _
  rw [Set.indicator_apply]
  exact h (P.run ω)

end Report

theorem inverse_mean (P : Law) : Report P (fun w => 1/w.dim) P.invDim :=
  ⟨P.inv_integrable,rfl⟩

theorem inverse_pos (P : Law) : 0 < P.invDim := by
  have f (w : P.Ω) : 0 < (1:ℝ)/(P.run w).dim := one_div_pos.mpr (P.run w).dim_pos
  have hs : Function.support (fun w => (1:ℝ)/(P.run w).dim) = Set.univ :=
    Set.eq_univ_of_forall fun w => (f w).ne'
  rw [Law.invDim,integral_pos_iff_support_of_nonneg (fun w => (f w).le) P.inv_integrable,hs]
  simp

theorem inverse_lower {P : Law} {D : ℕ} (h : P.capped D) : (1:ℝ)/D ≤ P.invDim := by
  nth_rw 1 [← (Report.const P ((1:ℝ)/D)).value]
  apply integral_mono_ae (integrable_const _) P.inv_integrable
  filter_upwards [h] with w dw
  exact one_div_le_one_div_of_le (P.run w).dim_pos (by exact_mod_cast dw)

end FlagResolution
