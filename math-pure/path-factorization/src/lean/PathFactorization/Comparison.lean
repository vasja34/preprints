module

public import PathFactorization.Cone
public import PathFactorization.Rounding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Only the target score count enters the comparison. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open Finset
open scoped NNReal Classical

variable {E : Type*} [MetricSpace E] [RadialMetricAction E] [IsCompleteCAT0 E]

def expand (b : E) (w : ℝ → ℝ) (x : ℝ → E) : List ℝ → E
  | [] => b
  | t :: l => ((w t).toNNReal • x t) ⊞₂ expand b w x l

theorem expand_dist (b : E) (w : ℝ → ℝ) (x y : ℝ → E) (l : List ℝ) (hl : l.Nodup) :
    dist (expand b w x l) (expand b w y l) ≤
      ∑ t ∈ l.toFinset, ((w t).toNNReal : ℝ) * dist (x t) (y t) := by
  induction l with
  | nil => simp [expand]
  | cons t l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, sum_insert (by simpa using hl.1), expand, expand]
    apply (dist_bound _ _ _ _).trans
    rw [dist_identity]
    exact add_le_add le_rfl (ih hl.2)

/-- Common-chain coordinates on the two sides after recoding. The three points at
a threshold are two elementary marks and their common refinement. -/
structure Charts (T : Table) (v z : E) (n : ℕ) where
  target : Finset ℝ
  small : target.card ≤ n
  actual : target.Nonempty
  covers : ∀ c ∈ T.cells, c.2 ∈ target
  read : ∀ (q : Nearest target), Monotone q.snap → ∀ G : Grid target,
    ∃ (base : E) (left right joint : ℝ → E),
      v = expand base G.width right G.nodes.toList ∧
      dist z (expand base G.width left G.nodes.toList) ^ 2 =
        ∑ c ∈ T.cells, T.mass c * (c.1-q.snap c.1)^2 ∧
      ∀ t ∈ G.nodes, dist (left t) (joint t)^2 + dist (right t) (joint t)^2 =
        T.variation q.snap t

def penalty (n : ℕ) : ℝ := 1 + 2 * √(2 * ((n-1 : ℕ) : ℝ))

theorem penalty_ge (n : ℕ) : 1 ≤ penalty n := by
  unfold penalty
  exact le_add_of_nonneg_right (by positivity)

omit [RadialMetricAction E] [IsCompleteCAT0 E] in
theorem refinement_bound (x y j : E) :
    dist x y ^ 2 ≤ 2 * (dist x j ^ 2 + dist y j ^ 2) := by
  have h := dist_triangle_right x y j
  nlinarith [sq_nonneg (dist x j - dist y j), pow_le_pow_left₀ dist_nonneg h 2]

omit [RadialMetricAction E] [IsCompleteCAT0 E] in
theorem sq_sum_limit {s : Finset ℝ} (G : Grid s) (x y : ℝ → E) :
    (∑ t ∈ G.nodes, ((G.width t).toNNReal : ℝ) * dist (x t) (y t))^2 ≤
      G.nodes.card * ∑ t ∈ G.nodes, G.width t ^ 2 * dist (x t) (y t)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq G.nodes (fun _ => (1:ℝ))
    (fun t => ((G.width t).toNNReal : ℝ) * dist (x t) (y t))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, mul_pow] at h
  apply h.trans
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [Real.coe_toNNReal _ (G.pos _ ht).le]

theorem reverse_transport {v z : E} {n : ℕ} (T : Table) (C : Charts T v z n) :
    dist z v ≤ penalty n * √T.energy := by
  obtain ⟨q⟩ := Nearest.exists_nearest C.actual
  obtain ⟨G⟩ := Grid.exists_grid C.target
  obtain ⟨b,x,y,j,hv,hz,hj⟩ := C.read q q.monotone G
  let r := expand b G.width x G.nodes.toList
  have h₀ : dist z r ≤ √T.energy :=
    (Real.le_sqrt dist_nonneg T.energy_nonneg).mpr (hz.le.trans (T.rounding_cost q C.covers))
  have h₁ : ∑ t ∈ G.nodes, G.width t ^ 2 * dist (x t) (y t)^2 ≤ 8 * T.energy := by
    calc
      _ ≤ ∑ t ∈ G.nodes, 2 * (G.width t ^ 2 * T.variation q.snap t) := by
        refine sum_le_sum fun t ht => ?_
        rw [mul_left_comm, ← hj t ht]
        exact mul_le_mul_of_nonneg_left (refinement_bound _ _ _) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        linarith [T.crossing_cost q G C.covers]
  have hc : (G.nodes.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast G.size.trans (Nat.sub_le_sub_right C.small _)
  have h₂ : dist r v ^ 2 ≤ ((n-1 : ℕ) : ℝ) * (8 * T.energy) := by
    have hf := expand_dist b G.width x y G.nodes.toList (nodup_toList _)
    rw [toList_toFinset] at hf
    rw [hv]
    exact (pow_le_pow_left₀ dist_nonneg hf 2).trans ((sq_sum_limit G x y).trans
      (mul_le_mul hc h₁ (sum_nonneg fun _ _ => by positivity) (by positivity)))
  have hp := T.energy_nonneg
  have h₃ : dist r v ≤ (2 * √(2 * ((n-1 : ℕ) : ℝ))) * √T.energy := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt (by positivity)]
    linarith
  apply (dist_triangle z r v).trans
  unfold penalty
  rw [add_mul, one_mul]
  exact add_le_add h₀ h₃

end PathFactorization
