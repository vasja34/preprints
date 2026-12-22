module

public import Borrowing.Coupled

@[expose] public section

/-! Change of variable on each positive branch, allowing any zero slots in the lists. -/
noncomputable section
namespace Borrowing
open MeasureTheory Finset Real
variable {m n : ℕ}

structure Allocation (p : Spectrum m) where
  weights : Shares (Fin m)
  pos : Fin m → ℝ → ℝ
  measurable : ∀ j, Measurable (pos j)
  absent : ∀ j, p j = 0 → ∀ x, weights.rate j x = 0
  marginal : ∀ j, 0 < p j → ∀ f : ℝ → ℝ, Integrable f ray →
    Integrable (fun x => weights.rate j x * f (pos j x)) ray ∧
    (∫ x, weights.rate j x * f (pos j x) ∂ray) = ∫ y, f y ∂ray

variable {p : Spectrum m} (A : Allocation p)

theorem inactive {j : Fin m} (hj : p j = 0) (x : ℝ) : A.weights.rate j x = 0 :=
  A.absent j hj x

theorem counted_pullback (j : Fin m) (f : ℝ → ℝ) (hf : Integrable f ray) :
    Integrable (fun x => A.weights.rate j x * (p j * f (A.pos j x))) ray ∧
    (∫ x, A.weights.rate j x * (p j * f (A.pos j x)) ∂ray) = p j * ∫ y, f y ∂ray := by
  rcases (p.nonneg j).eq_or_lt with hj|hj
  · simp [← hj]
  have h := A.marginal j hj (fun x => p j*f x) (hf.const_mul _)
  rw [integral_const_mul] at h
  exact h

def pull (f : ℝ → ℝ) (j : Fin m) (s : ℝ) := √(p j) * f (A.pos j s)

theorem pull_measurable {f : ℝ → ℝ} (hf : Measurable f) (j) :
    Measurable (pull A f j) := (hf.comp (A.measurable j)).const_mul _

theorem pull_energy {f : ℝ → ℝ} (hi : Integrable (fun x => f x ^ 2) ray) :
    Integrable (squareMix A.weights (pull A f)) ray ∧
    (∫ s, squareMix A.weights (pull A f) s ∂ray) = ∫ x, f x ^ 2 ∂ray := by
  have hh (j : Fin m) := counted_pullback A j _ hi
  have he : squareMix A.weights (pull A f) = fun s =>
      ∑ j, A.weights.rate j s * (p j * f (A.pos j s)^2) := by
    funext s
    simp only [squareMix,pull,mul_pow,sq_sqrt (p.nonneg _)]
  rw [he]
  have ht : ∀ j ∈ univ, Integrable (fun s => A.weights.rate j s *
    (p j * f (A.pos j s)^2)) ray := fun j _ => (hh j).1
  refine ⟨integrable_finsetSum _ ht,?_⟩
  rw [integral_finsetSum _ ht,sum_congr rfl (fun j _ => (hh j).2),← sum_mul,p.unit,one_mul]

theorem pull_within {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable (fun x => f x ^ 2) ray)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∫ x, f x ^ 2 ∂ray ≤ r^2) :
    Within A.weights (pull A f) r :=
  ⟨hr,pull_measurable A hf,(pull_energy A hi).1,(pull_energy A hi).2.trans_le hb⟩

theorem step_energy (w : Catalyst n) :
    Integrable (squareMix A.weights (pull A (cellStep w))) ray ∧
    (∫ s, squareMix A.weights (pull A (cellStep w)) s ∂ray) = 1 := by
  have ht : (fun x => cellStep w x ^ 2) = cellStep (fun i => w i^2) :=
    (funext (step_apply w (fun t => t^2) (by norm_num))).symm
  have hi : Integrable (fun x => cellStep w x ^ 2) ray := by
    rw [ht]
    exact (step_integrable _).integrableOn
  have h := pull_energy A hi
  rw [show (∫ x, cellStep w x ^ 2 ∂ray) = 1 by
    change (∫ x, (fun x => cellStep w x^2) x ∂ray) = _
    rw [ht,ray,step_positive_total,w.unit]] at h
  exact h

end Borrowing
