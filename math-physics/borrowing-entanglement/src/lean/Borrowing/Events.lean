module

public import Borrowing.Rank
public import Borrowing.Semiplane

@[expose] public section

/-! A concrete presentation of every pair of Gaussian steps in a lattice of events. -/
noncomputable section
namespace Borrowing
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

def Events (E : Type*) [MeasurableSpace E] := {s : Set E // MeasurableSet s}

variable {E : Type*} [MeasurableSpace E]

instance : Lattice (Events E) :=
  Subtype.lattice (fun _ _ ha hb => ha.union hb) (fun _ _ ha hb => ha.inter hb)

instance : OrderBot (Events E) := Subtype.orderBot MeasurableSet.empty

def eventDimension (μ : Measure E) [IsFiniteMeasure μ] : Dimension (Events E) where
  size A := μ.real A.val
  mono _ _ h := measureReal_mono h
  modular _ B := measureReal_union_add_inter B.property

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]

def stepEvent (a : E) (t : ℝ) : Events E :=
  ⟨upperStep a t,measurableSet_le measurable_const (by fun_prop)⟩

end

variable {ι σ : Type*} [Fintype ι] {n : ℕ} (q : ι → ℕ) [∀ j, NeZero (q j)]
  (w : Catalyst n) (a : σ → ι → ℝ)

theorem event_presentation (t : σ → ℝ) :
    Presented (eventDimension (stdGaussian (Layers n q)))
      (fun i => stepEvent (before q w (a i)) (t i))
      (fun i => stepEvent (after q w (a i)) (t i)) q w a t := fun _ => ⟨rfl,rfl,rfl⟩

theorem event_loss {v : ι → ℝ} (hv : ∀ j, 0 ≤ v j) :
    let δ := eventDimension (stdGaussian (Layers n q))
    let U := stepEvent (before q w v) 0
    let V := stepEvent (after q w v) 0
    δ.size U - δ.size (U ⊓ V) = arccos (correlation q w v)/(2*π) := by
  change (stdGaussian (Layers n q)).real (upperStep (before q w v) 0) -
    (stdGaussian (Layers n q)).real
      (upperStep (before q w v) 0 ∩ upperStep (after q w v) 0) = _
  rw [step_difference]
  obtain ⟨hr,hr',hc,he⟩ := grouped_gram q w hv
  rcases (sum_nonneg (s:=univ) fun j _ => hv j).eq_or_lt with h | h
  · have hb := gaussian_angle hr hr' hc he 0
    simp only [correlation,h.symm,ite_true,arccos_one,zero_div] at hb ⊢
    exact le_antisymm hb measureReal_nonneg
  · exact zero_angle (by rw [before,vector_variance q w hv]; exact h) hr hr' hc he

end Borrowing
