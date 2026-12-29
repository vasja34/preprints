module

public import FlagResolution.Exceptional

/-! # Weighted lists of flag triples over a common field -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open MeasureTheory

structure Deck (K : Type) [Field K] where
  Index : Type
  [finite : Fintype Index]
  mass : Index → ℝ
  draw : Index → Draw
  field : ∀ j, (draw j).scalars = ⟨K,inferInstance⟩
  limit : ∀ j, (draw j).dim ≤ 8
  nn : ∀ j, 0 ≤ mass j
  total : ∑ j, mass j = 1

attribute [instance] Deck.finite

namespace Deck

variable {K : Type} [Field K] (d : Deck K)

def expect (f : Draw → ℝ) := ∑ j, d.mass j * f (d.draw j)
def read (i : Query) := d.expect (fun w => w.read i)
def cost (m : ℕ) := d.expect (event m)
def right (h : ℝ) := ∀ i : Query, i.onSet (window h) → d.read i = flat Q i
def massFn : Mix.Mass d.Index :=
  ⟨d.mass,d.nn,by rw [← d.total]; exact hasSum_fintype _⟩

def model : Law :=
  let : MeasurableSpace d.Index := ⊤
  Mix.law d.massFn d.draw

theorem finite_model : Finite d.model.Ω := by change Finite d.Index; infer_instance

theorem model_mean (i : Query) : d.model.mean i = d.read i := by
  let : MeasurableSpace d.Index := ⊤
  exact Mix.mean d.massFn (run := d.draw) (hasSum_fintype _)

theorem model_cost (m : ℕ) : d.model.tail m = d.cost m := by
  let : MeasurableSpace d.Index := ⊤
  apply Mix.tail d.massFn (run := d.draw)
  simp only [cost,expect,event,mul_ite,mul_one,mul_zero]
  exact hasSum_fintype _

theorem model_fit {h : ℝ} (t : d.right h) : fit h d.model := by
  intro i hi
  rw [model_mean,t i hi]

theorem on_support (p : Draw → Prop) (t : ∀ j, 0 < d.mass j → p (d.draw j)) :
    ∀ᵐ ω ∂d.model.μ, p (d.model.run ω) := by
  let : MeasurableSpace d.Index := ⊤
  change ∀ᵐ j ∂Mix.measure d.massFn, p (d.draw j)
  rw [ae_iff,Mix.measure,Measure.sum_apply _ (by trivial)]
  apply tsum_eq_zero_iff.mpr
  intro j
  by_cases v : 0 < d.mass j
  · simp [Measure.dirac_apply',t j v]
  · rw [smul_apply,smul_eq_mul,ENNReal.ofReal_eq_zero.mpr (show d.massFn.value j ≤ 0
      from le_of_not_gt v),zero_mul]

end Deck
end FlagResolution.Window
