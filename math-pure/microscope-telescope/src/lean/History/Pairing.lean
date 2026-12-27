module

public import History.Axes
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Coupling two copies of the same finite table by exchanging the
three central signs and keeping the entire Y label. -/
namespace History
noncomputable section
variable {α : Type} [Fintype α]

structure Matching (v : α → ℝ) (l : α → Label) where
  weight : α × α → ℝ
  positive : ∀ x, 0 ≤ weight x
  first : ∀ i, ∑ j, weight (i,j) = v i
  second : ∀ j, ∑ i, weight (i,j) = v j
  paired : ∀ x, weight x ≠ 0 → l x.2 = exchange (l x.1)

def groupWeight (v : α → ℝ) (l : α → Label) (s : Label) :=
  ∑ j, if l j = s then v j else 0

def linked (v : α → ℝ) (l : α → Label) (x : α × α) : ℝ :=
  if l x.2 = exchange (l x.1) then v x.1 * v x.2 / groupWeight v l (l x.1) else 0

theorem link_symmetric {v : α → ℝ} {l : α → Label}
    (eq : ∀ s, groupWeight v l s = groupWeight v l (exchange s)) (i j : α) :
    linked v l (i,j) = linked v l (j,i) := by
  have iff : l i = exchange (l j) ↔ l j = exchange (l i) := by
    constructor <;> intro h <;> rw [h, exchange_twice]
  simp only [linked, iff]
  split
  · next h => rw [h, ← eq, mul_comm]
  · rfl

theorem group_at_least {v : α → ℝ} (l : α → Label) (pos : ∀ i, 0 ≤ v i) (i : α) :
    v i ≤ groupWeight v l (l i) := by
  unfold groupWeight
  have nonneg (j : α) (_ : j ∈ Finset.univ) :
      0 ≤ if l j = l i then v j else (0 : ℝ) := by split <;> simp [pos]
  simpa using Finset.single_le_sum nonneg (Finset.mem_univ i)

theorem link_mass {v : α → ℝ} {l : α → Label} (pos : ∀ i, 0 ≤ v i)
    (eq : ∀ s, groupWeight v l s = groupWeight v l (exchange s)) (i : α) :
    ∑ j, linked v l (i,j) = v i := by
  calc
    _ = v i * groupWeight v l (exchange (l i)) / groupWeight v l (l i) := by
      unfold groupWeight
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [linked, groupWeight]
      split <;> simp
    _ = _ := by
      rw [← eq]
      by_cases h : v i = 0
      · simp [h]
      · have nz : 0 < groupWeight v l (l i) :=
          lt_of_lt_of_le (lt_of_le_of_ne (pos i) (Ne.symm h)) (group_at_least l pos i)
        exact mul_div_cancel_right₀ _ nz.ne'

def makeMatching {v : α → ℝ} {l : α → Label} (pos : ∀ i, 0 ≤ v i)
    (eq : ∀ s, groupWeight v l s = groupWeight v l (exchange s)) : Matching v l where
  weight := linked v l
  positive x := by
    have h := (pos x.1).trans (group_at_least l pos x.1)
    unfold linked
    split
    · exact div_nonneg (mul_nonneg (pos _) (pos _)) h
    · exact le_rfl
  first := link_mass pos eq
  second j := by
    simp_rw [link_symmetric eq _ j]
    exact link_mass pos eq j
  paired x nz := by
    by_contra h
    simp [linked, h] at nz

variable {v : α → ℝ} {l : α → Label}

theorem total_weight (m : Matching v l) (total : ∑ i, v i = 1) :
    ∑ x, m.weight x = 1 := by
  rw [Fintype.sum_prod_type]
  simpa only [m.first] using total

theorem average_pair (m : Matching v l) (f : α → ℝ) :
    ∑ x, m.weight x * ((f x.1 + f x.2) / 2) = ∑ i, v i * f i := by
  have fst : ∑ x, m.weight x * f x.1 = ∑ i, v i * f i := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul, m.first]
  have snd : ∑ x, m.weight x * f x.2 = ∑ i, v i * f i := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.sum_mul, m.second]
  simp only [← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib, fst, snd]
  ring

def axisMatching {p t : ℝ} {w : Weights} (law : Joint p t w)
    (hp : 0 ≤ p) (half : p ≤ 1/2) : Matching (axisWeight w p) label :=
  makeMatching (axis_nonneg law hp half) fun l => by
    simpa [event,groupWeight] using equal_labels law l

end
end History
