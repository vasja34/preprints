module

public import FlagResolution.Charge

/-! # Reduction in the maximum possible mean after inserting reflected cuts -/

@[expose] public section
noncomputable section
namespace FlagResolution

def saving (q : ℝ → ℝ) (a b c : ℝ) :=
  q b - q (2*b-a) - (q (2*c-b) - q (2*c-a))

theorem split_cost (q : ℝ → ℝ) (a b c : ℝ) :
    cost q a c = cost q a b + cost q b c + saving q a b c := by
  unfold cost saving
  ring

namespace Grid.Profile
open Ladder

variable {q : ℝ → ℝ} {h : ℝ} {P : Law} {s : Set ℝ}

theorem refinement (p : Profile q h) (e : P.matchesOn (flat q) s)
    (neg : ∀ x ∈ s, -x ∈ s) (sub : grid h ⊆ s)
    (i : ℕ) {x : ℝ} (a : x ∈ s) (l : i*h < x) (u : x < radius h i) :
    P.invDim + saving q (i*h) x (radius h i) ≤ q 0 - q h := by
  rw [radius_eq] at u ⊢
  have start := initial e p.symm neg (sub (grid_zero h))
  have walk := march p e neg sub 0 i
  simp only [Nat.cast_zero,zero_mul,zero_add] at walk
  have y := show 0 ≤ (i:ℝ)*h from mul_nonneg (Nat.cast_nonneg _) p.pos.le
  have b := local_bound e p.symm neg (sub (grid_nat h i)) a y l
  have c := local_bound e p.symm neg a (sub (grid_nat h (i+1))) (y.trans l.le) u
  have d := charge_cap p e neg sub (i+1)
  have f := split_cost q (i*h) x (((i+1:ℕ):ℝ)*h)
  rw [drop_cost] at f
  have r : drop q h 0 = q 0 - q h := by simp [drop,radius]
  linarith

theorem no_common (profile : ∀ h > 0, Profile q h) (cont : ContinuousAt q 0) (P : Law) :
    ¬ ∀ h > 0, P.matchesOn (flat q) (grid h) := by
  intro e
  obtain ⟨δ,pos,b⟩ := Metric.continuousAt_iff.mp cont _ (inverse_pos P)
  have h := half_pos pos
  have a := (profile _ h).maximum P (e _ h)
  have v := b (show dist (δ/2) 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_pos h]; linarith)
  rw [Real.dist_eq,abs_lt] at v
  linarith

end Grid.Profile
end FlagResolution
