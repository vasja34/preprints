module

public import BrownianNeighbours.Heat

@[expose] public section
noncomputable section
namespace BrownianNeighbours


def unlike (a b : Bool) : ℕ := if a = b then 0 else 1

def demand2 (x t u : Bool) : ℕ := unlike x t + unlike x u + unlike t u

def charge (x t u s band : Bool) : ℕ :=
  if band then 1 else unlike x s + unlike t s + unlike u s

theorem colour_cases (x t u : Bool) :
    demand2 x t u = if x = t ∧ t = u then 0 else 2 := by
  cases x <;> cases t <;> cases u <;> decide

theorem band_count (x t u s band : Bool) :
    demand2 x t u ≤ 2 * charge x t u s band := by
  cases x <;> cases t <;> cases u <;> cases s <;> cases band <;> decide

theorem any_album {ι : Type*} (A : Finset ι) (x t u s band : ι → Bool) (mass : ι → ℝ)
    (pos : ∀ i ∈ A, 0 ≤ mass i) :
    (∑ i ∈ A, mass i * (demand2 (x i) (t i) (u i) : ℝ)) / 2 ≤
     ∑ i ∈ A, mass i * (charge (x i) (t i) (u i) (s i) (band i) : ℝ) := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have h : (demand2 (x i) (t i) (u i) : ℝ) ≤ 2 * (charge (x i) (t i) (u i) (s i) (band i) : ℝ) :=
    by exact_mod_cast band_count (x i) (t i) (u i) (s i) (band i)
  linarith [mul_le_mul_of_nonneg_left h (pos i hi)]

def excess (x s h : ℝ) := max (|x - s| - h) 0

theorem charge_pair (x y s h : ℝ) : |x-y| ≤ 2*h + excess x s h + excess y s h := by
  unfold excess
  have a := le_max_left (|x-s|-h) 0
  have b := le_max_left (|y-s|-h) 0
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (x-s),neg_le_abs (x-s),le_abs_self (y-s),neg_le_abs (y-s)]

theorem clip_range (x y z s h : ℝ) :
    (|x-y| + |x-z| + |y-z|) / 2 ≤ 2*h + excess x s h + excess y s h + excess z s h := by
  have a : 0 ≤ excess x s h := le_max_right _ _
  have b : 0 ≤ excess y s h := le_max_right _ _
  have c : 0 ≤ excess z s h := le_max_right _ _
  have p := charge_pair x y s h
  have q := charge_pair x z s h
  have r := charge_pair y z s h
  rcases le_total 0 (x-y) with i|i <;> rcases le_total 0 (x-z) with j|j <;>
    rcases le_total 0 (y-z) with k|k <;>
    first | rw [abs_of_nonneg i] at p ⊢ | rw [abs_of_nonpos i] at p ⊢
  all_goals first | rw [abs_of_nonneg j] at q ⊢ | rw [abs_of_nonpos j] at q ⊢
  all_goals first | rw [abs_of_nonneg k] at r ⊢ | rw [abs_of_nonpos k] at r ⊢
  all_goals linarith

theorem measured_gap {mid actual cost : ℝ}
    (v : (0.01985710:ℝ) ≤ mid) (b : cost ≤ 0.01491196)
    (err : |actual-mid| ≤ 10*(4/25:ℝ)^2/(4*4096)) :
    0.0049 < actual-cost := by
  linarith [(abs_le.mp err).1]

theorem nine_cells (err : Fin 9 → ℝ) (cost : ℝ)
    (pos : 0.0049 < cost) (need : cost ≤ ∑ i, |err i|) :
    ∃ i, 0.00054 < |err i| := by
  by_contra! h
  have u : (∑ i, |err i|) ≤ ∑ _ : Fin 9, (0.00054:ℝ) := Finset.sum_le_sum fun i _ => h i
  norm_num [Finset.sum_const] at u
  linarith

theorem euclidean_repair {d c : ℝ} (d0 : 0 ≤ d) (cap : c ≤ 8.01)
    (need : 0.0174 < c*d) : 0.002 < d := by
  linarith [mul_le_mul_of_nonneg_right cap d0]

end BrownianNeighbours
