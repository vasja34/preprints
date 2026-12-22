module

public import Borrowing.Angle
public import Borrowing.Minimax

@[expose] public section

/-! A single pair of orderings per group, independent of the column variances. -/
noncomputable section
namespace Borrowing
open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {n : ℕ} (q : ι → ℕ) [∀ j, NeZero (q j)]

abbrev Layers (n : ℕ) (q : ι → ℕ) := EuclideanSpace ℝ (Σ j, Fin (n*q j))

def coefficientVector (w : Catalyst n) (a : ι → ℝ) (p : ∀ j, Spectrum (q j)) : Layers n q :=
  WithLp.toLp 2 fun l => √(a l.1) * branch w (p l.1) l.2

def before (w : Catalyst n) (a : ι → ℝ) :=
  coefficientVector q w a (fun j => purePair (q j))
def after (w : Catalyst n) (a : ι → ℝ) :=
  coefficientVector q w a (fun j => uniform (q j))

def copiesCost (w : Catalyst n) (m : ℕ) [NeZero m] := cost w (purePair m) (uniform m)
def lossSum (w : Catalyst n) (a : ι → ℝ) := ∑ j, a j * copiesCost w (q j)^2
def correlation (w : Catalyst n) (a : ι → ℝ) :=
  if ∑ j, a j = 0 then 1 else 1 - lossSum q w a / (2*∑ j, a j)

omit [∀ j, NeZero (q j)] in
theorem vector_overlap (w : Catalyst n) {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    (r p : ∀ j, Spectrum (q j)) :
    ⟪coefficientVector q w a r,coefficientVector q w a p⟫ =
    ∑ j, a j * overlap w (r j) (p j) := by
  rw [PiLp.inner_apply,Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [overlap,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [coefficientVector,WithLp.ofLp_toLp,Real.inner_apply]
  rw [mul_mul_mul_comm,← sq, sq_sqrt (ha j)]

omit [∀ j, NeZero (q j)] in
theorem vector_variance (w : Catalyst n) {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    (p : ∀ j, Spectrum (q j)) :
    ⟪coefficientVector q w a p,coefficientVector q w a p⟫ = ∑ j, a j := by
  rw [vector_overlap _ _ ha]
  have hu : ∀ j, overlap w (p j) (p j) = 1 := fun j => by
    have h := overlap_cost w (p j) (p j)
    rw [cost_self] at h
    linarith
  simp only [hu,mul_one]

theorem weighted_loss (w : Catalyst n) {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ⟪before q w a,after q w a⟫ = (∑ j, a j) - lossSum q w a / 2 := by
  rw [before,after,vector_overlap q w ha,lossSum,Finset.sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [copiesCost]
  rw [← overlap_cost]
  ring

theorem loss_limits (w : Catalyst n) {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) :
    0 ≤ lossSum q w a ∧ lossSum q w a ≤ 2*∑ j, a j := by
  refine ⟨sum_nonneg (fun j _ => mul_nonneg (ha j) (sq_nonneg _)),?_⟩
  rw [mul_sum]
  unfold lossSum copiesCost
  refine sum_le_sum fun j _ => ?_
  rw [← overlap_cost]
  linarith only [mul_nonneg (ha j) (overlap_nonneg w (purePair (q j)) (uniform (q j)))]

theorem grouped_gram (w : Catalyst n) {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) :
    0 ≤ correlation q w a ∧ correlation q w a ≤ 1 ∧
    ⟪before q w a,after q w a⟫ = correlation q w a * ⟪before q w a,before q w a⟫ ∧
    ⟪after q w a,after q w a⟫ = ⟪before q w a,before q w a⟫ := by
  rw [weighted_loss q w ha,before,after,vector_variance q w ha,vector_variance q w ha]
  obtain ⟨hl,hu⟩ := loss_limits q w ha
  have hv := sum_nonneg (s:=univ) fun j _ => ha j
  unfold correlation
  split
  next h => constructor <;> [norm_num; refine ⟨le_rfl,by linarith,rfl⟩]
  next h =>
    have hp := lt_of_le_of_ne hv (Ne.symm h)
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith)),
      sub_le_self _ (div_nonneg hl (by positivity)),?_,rfl⟩
    field_simp

end Borrowing
