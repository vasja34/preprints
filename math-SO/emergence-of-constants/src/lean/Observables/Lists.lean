import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace Observables

/-- Entries are prices. Repeated equal entries represent distinct choices. -/
def spend (l : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, s => (l.map (fun v => if v ≤ s then spend l j (s-v) else 0)).sum

def words (l : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | j+1 => l.flatMap fun v => (words l j).map (v :: ·)

theorem flat_size (l : List ℕ) (f : ℕ → List (List ℕ)) (p : List ℕ → Bool) :
    ((l.flatMap f).filter p).length =
      (l.map fun v => ((f v).filter p).length).sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp [List.filter_append, ih]

theorem pay_head (l : List (List ℕ)) (v s : ℕ) :
    (((l.map (v :: ·)).filter (fun w => decide (w.sum ≤ s))).length) =
      if v ≤ s then (l.filter fun w => decide (w.sum ≤ s-v)).length else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    by_cases h : v ≤ s
    · simp [h,show v + a.sum ≤ s ↔ a.sum ≤ s-v by omega]
      split <;> simp_all
    · simp [h, show ¬v + a.sum ≤ s by omega]
      simp_all

theorem allowance_count (l : List ℕ) (j s : ℕ) :
    ((words l j).filter fun w => decide (w.sum ≤ s)).length = spend l j s := by
  induction j generalizing s with
  | zero => simp [words,spend]
  | succ j ih =>
    rw [words,flat_size,spend]
    simp_rw [pay_head,ih]

theorem independent_budgets (l : List ℕ) (j : ℕ) : (words l j).length = l.length ^ j := by
  induction j with
  | zero => simp [words]
  | succ j ih =>
    have h (m : List ℕ) :
        (m.flatMap (fun v => (words l j).map (v :: ·))).length =
        m.length * l.length ^ j := by
      induction m with
      | nil => simp
      | cons v m h => simp [h,ih,add_mul,add_comm]
    rw [words,h,pow_succ,mul_comm]

def firstTray : List ℕ := [0,1,1,2,2,3,3,3,3,4,4]
def secondTray : List ℕ := [0,1,1,3,3,4,4,4,4,4,4]

theorem tray_check : firstTray.length = 11 ∧ secondTray.length = 11 ∧
    spend firstTray 1 3 = 9 ∧ spend secondTray 1 3 = 5 ∧
    spend firstTray 2 4 = 53 ∧ spend secondTray 2 4 = 33 := by decide

theorem boundary_check : spend [0,1,1,4,4] 2 4 = 13 ∧
    spend [0,1,1,1,1,1,1] 2 1 = 13 := by decide

end Observables
