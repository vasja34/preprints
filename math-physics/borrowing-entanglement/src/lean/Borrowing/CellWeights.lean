module

public import Borrowing.Flow

@[expose] public section

/-! Each named slot has capacity at most one. Unnamed tails may carry some of the rate. -/
noncomputable section
namespace Borrowing
open Finset MeasureTheory Real
variable {ι : Type*} [Fintype ι]

structure Capacity (ι : Type*) [Fintype ι] where
  mass : ι → ℝ → ℝ
  nonneg : ∀ i x, 0 ≤ mass i x
  sum_le : ∀ x, ∑ i, mass i x ≤ 1
  finite : ∀ i, Integrable (mass i) ray
  bound : ∀ i, ∫ x, mass i x ∂ray ≤ 1

theorem capacity_le (U : Capacity ι) (i : ι) (x : ℝ) : U.mass i x ≤ 1 :=
  (single_le_sum (f:=fun j => U.mass j x) (fun j _ => U.nonneg j x)
    (mem_univ i)).trans (U.sum_le x)

variable {m n : ℕ} {p : Spectrum m} (A : Allocation p) (w : Catalyst n)

def slotLabel (w : Catalyst n) (p : Spectrum m) := (Tuple.sortDesc (product w p)).trans finProdFinEquiv.symm

def arrival (i : Fin n) (j : Fin m) (s : ℝ) :=
  A.weights.rate j s * (rankCell i).indicator (fun _ => (1:ℝ)) (A.pos j s)

theorem arrival_size (i : Fin n) (j : Fin m) :
    Integrable (arrival A i j) ray ∧ (∫ s, arrival A i j s ∂ray) ≤ 1 := by
  rcases (p.nonneg j).eq_or_lt with hj|hj
  · have hz : arrival A i j = fun _ => 0 := by
      funext x
      rw [arrival,inactive A hj.symm,zero_mul]
    simp [hz]
  have hi : Integrable ((rankCell i).indicator (fun _ => (1:ℝ))) ray :=
    (cell_integrable i 1).integrableOn
  refine ⟨(A.marginal j hj _ hi).1,(A.marginal j hj _ hi).2.trans_le ?_⟩
  rw [integral_indicator (cell_measurable i),setIntegral_const,smul_eq_mul,mul_one]
  apply le_trans _ (volume_cell i).le
  exact ENNReal.toReal_mono (by unfold rankCell; finiteness) (Measure.restrict_le_self _)

theorem arrival_one (j : Fin m) (s : ℝ) :
    ∑ i : Fin n, arrival A i j s ≤ A.weights.rate j s := by
  simp only [arrival,← mul_sum,← cell_expand (fun _ : Fin n => (1:ℝ))]
  apply mul_le_of_le_one_right (A.weights.nonneg _ _)
  unfold cellStep extended
  split_ifs <;> norm_num

def occupied : Capacity (Fin (n*m)) where
  mass l := arrival A (slotLabel w p l).1 (slotLabel w p l).2
  nonneg _ s := mul_nonneg (A.weights.nonneg _ s) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  sum_le s := by
    rw [Equiv.sum_comp (slotLabel w p) (fun l => arrival A l.1 l.2 s),Fintype.sum_prod_type,sum_comm]
    exact (sum_le_sum fun j _ => arrival_one A j s).trans_eq (A.weights.unit s)
  finite l := (arrival_size A _ _).1
  bound l := (arrival_size A _ _).2

theorem slot_mean (x : ℝ) :
    mixtureMean A.weights (pull A (cellStep w)) x =
    ∑ l, branch w p l * (occupied A w).mass l x := by
  have he : ∀ l, branch w p l = w (slotLabel w p l).1 * √(p (slotLabel w p l).2) :=
    fun _ => rfl
  simp only [he,occupied]
  rw [Equiv.sum_comp (slotLabel w p)
    (fun l => w l.1 * √(p l.2) * arrival A l.1 l.2 x),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [pull,cell_expand,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold arrival
  by_cases h : A.pos j x ∈ rankCell i
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    ring
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]
  ring

end Borrowing
