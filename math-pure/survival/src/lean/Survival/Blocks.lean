module

public import Survival.Ranks

@[expose] public section
noncomputable section
namespace Survival

/-- Length of a cyclic module of height h in the kth window. -/
def present (h k : ℕ) := min h k

/-- A length-h subobject starting after t invisible layers. -/
def shiftedLength (h t k : ℕ) := present (h+t) k - present t k

def layerHit (h t k : ℕ) := if t < k ∧ k ≤ t+h then 1 else 0

theorem shift_formula (h t k : ℕ) :
    shiftedLength h t k = min h (k-t) := by
  unfold shiftedLength present
  omega

theorem delay_zero {h t k : ℕ} (l : k ≤ t) :
    shiftedLength h t k = 0 := by rw [shift_formula]; omega

theorem visible {h t k : ℕ} (ht : t < k) (hh : k ≤ t+h) :
    shiftedLength h t k = k-t := by rw [shift_formula]; omega

theorem plateau {h t k : ℕ} (hk : t+h ≤ k) :
    shiftedLength h t k = h := by rw [shift_formula]; omega

theorem light_step (h t k : ℕ) :
    shiftedLength h t (k+1) = shiftedLength h t k + layerHit h t (k+1) := by
  rw [shift_formula,shift_formula]
  unfold layerHit
  split <;> omega

theorem sum_lights (h t n : ℕ) :
    ∑ k ∈ Finset.range n, layerHit h t (k+1) = shiftedLength h t n := by
  induction n with
  | zero => simp [shift_formula]
  | succ n ih => rw [Finset.sum_range_succ,ih,light_step]

theorem all_lights (h t : ℕ) :
    ∑ k ∈ Finset.range (t+h), layerHit h t (k+1) = h := by
  rw [sum_lights,plateau le_rfl]

/-- The cumulative length when the receiving group has fixed height h. -/
def remaining (h t k : ℕ) := present h k - present t k

theorem remaining_eq (h t k : ℕ) :
    remaining h t k = min (h-t) (k-t) := by
  unfold remaining present
  omega

theorem remaining_dead {h t : ℕ} (dead : h ≤ t) (k : ℕ) :
    remaining h t k = 0 := by rw [remaining_eq]; omega

theorem remaining_lights (h t k : ℕ) :
    remaining h t (k+1) = remaining h t k + layerHit (h-t) t (k+1) := by
  rw [remaining_eq,remaining_eq]
  unfold layerHit
  split <;> omega

theorem remaining_total {h k : ℕ} (t : ℕ) (u : h ≤ k) : remaining h t k = h-t := by
  rw [remaining_eq]
  omega

theorem first_separation {h t : ℕ} (lt : t < h) :
    (∀ k ≤ t, shiftedLength h t k = shiftedLength h h k) ∧
    shiftedLength h t (t+1) = 1 ∧ shiftedLength h h (t+1) = 0 ∧
    remaining h t (t+1) = 1 := by
  simp only [shift_formula,remaining_eq]
  constructor
  · intro k hk
    omega
  omega

theorem first_layer (h : ℕ) (positive : 0 < h) : remaining h 0 1 = 1 := by
  rw [remaining_eq]
  omega


end Survival
