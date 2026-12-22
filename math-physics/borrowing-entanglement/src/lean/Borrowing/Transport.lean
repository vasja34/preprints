module

public import Borrowing.CellScore

@[expose] public section

/-! The passage from a continuous matching to the finite sorted score, with replacement cost. -/
noncomputable section
namespace Borrowing
open MeasureTheory Real Finset
variable {m n : ℕ} {r p : Spectrum m} (A : Allocation r) (B : Allocation p)
  (w : Catalyst n)

def coupledDifference (g : ℝ → ℝ) (ij : Fin m × Fin m) (s : ℝ) :=
  pull A g ij.1 s - pull B g ij.2 s

theorem interval_matching :
    cost w r p ^ 2 ≤ ∫ s, squareMix (coupled A.weights B.weights)
      (coupledDifference A B (cellStep w)) s ∂ray := by
  let F := pull A (cellStep w)
  let G := pull B (cellStep w)
  let P := fun s => mixtureMean A.weights F s * mixtureMean B.weights G s
  have hm : Integrable P ray ∧ (∫ s, P s ∂ray) ≤ overlap w r p := by
    dsimp only [P,F,G]
    simp_rw [slot_mean]
    obtain ⟨hi,he⟩ := integrated_score (occupied A w) (occupied B w)
      (branch w r) (branch w p)
    exact ⟨hi,he.trans_le (traffic_score _ _ (branch_ordered w r) (branch_ordered w p)
      (branch_nonneg w r) (branch_nonneg w p))⟩
  have he : squareMix (coupled A.weights B.weights) (coupledDifference A B (cellStep w)) =
      fun s => squareMix A.weights F s + squareMix B.weights G s - 2*P s :=
    funext (mixed_distance _ _ F G)
  have hu := step_energy A w
  have hv := step_energy B w
  have ht : Integrable (fun s => squareMix A.weights F s+squareMix B.weights G s) ray :=
    hu.1.add hv.1
  rw [he]
  dsimp only
  rw [integral_sub ht (hm.1.const_mul 2)]
  dsimp only [F,G]
  rw [integral_add hu.1 hv.1,
    hu.2,hv.2,integral_const_mul,← overlap_cost]
  linarith only [hm.2]

theorem cells_bound {D : ℝ}
    (h : Within (coupled A.weights B.weights) (coupledDifference A B (cellStep w)) D) :
    cost w r p ≤ D :=
  (sq_le_sq₀ (cost_nonneg _ _ _) h.nonneg).mp ((interval_matching A B w).trans h.bound)

theorem replacement {f g : ℝ → ℝ} {e D : ℝ}
    (h : Within (coupled A.weights B.weights) (coupledDifference A B g) D)
    (hm : Measurable (fun x => f x-g x)) (he : 0 ≤ e)
    (hi : Integrable (fun x => (f x-g x)^2) ray)
    (hb : ∫ x, (f x-g x)^2 ∂ray ≤ e^2) :
    Within (coupled A.weights B.weights) (coupledDifference A B f) (D+2*e) := by
  have hl := within_left A.weights B.weights (pull_within A hm hi he hb)
  have hr := within_right A.weights B.weights (pull_within B hm hi he hb)
  rw [show D+2*e = D+e+e by ring]
  convert (h.add hl).sub hr using 1
  funext ij x
  simp only [coupledDifference,pull]
  ring

theorem finite_transport {g : ℝ → ℝ} {e D : ℝ}
    (h : Within (coupled A.weights B.weights) (coupledDifference A B g) D)
    (hg : Measurable g) (he : 0 ≤ e)
    (hi : Integrable (fun x => (cellStep w x-g x)^2) ray)
    (hb : ∫ x, (cellStep w x-g x)^2 ∂ray ≤ e^2) : cost w r p ≤ D+2*e :=
  cells_bound A B w (replacement A B h ((step_measurable w).sub hg) he hi hb)

end Borrowing
