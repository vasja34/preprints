import Observables.Lists
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Linarith

namespace Observables

open Finset

def bills (h : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, s => ∑ v ∈ range (s+1), h v * bills h j (s-v)

theorem group_price (l : List ℕ) (g : ℕ → ℕ) (s : ℕ) :
    (∑ v ∈ range (s+1), l.count v * g v) =
    (l.map (fun v => if v ≤ s then g v else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons,add_mul,sum_add_distrib,ih,List.map_cons,List.sum_cons]
    have h : ∀ v : ℕ, (if a == v then 1 else 0)*g v = if a=v then g v else 0 := by
      intro v
      split <;> simp_all
    simp_rw [h]
    by_cases hle : a ≤ s
    · have z : (∑ x ∈ range (s+1), if a=x then g x else 0) = g a := by
        rw [sum_eq_single a]
        · simp
        · intro b _ hneq
          simp [Ne.symm hneq]
        · simp [Nat.lt_succ_iff,hle]
      rw [z]
      simp [hle,add_comm]
    · have z : (∑ x ∈ range (s+1), if a=x then g x else 0) = 0 := by
        apply sum_eq_zero
        intro b hb
        simp only [mem_range] at hb
        simp [show a ≠ b by omega]
      rw [z]
      simp [hle]

theorem histogram_words (l : List ℕ) (j s : ℕ) :
    bills (fun v => l.count v) j s =
      ((words l j).filter fun w => decide (w.sum ≤ s)).length := by
  rw [allowance_count]
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [bills,spend]
    simp_rw [ih]
    exact group_price l (fun v => spend l j (s-v)) s

theorem prefix_bills (h g : ℕ → ℕ) (j s : ℕ)
    (eq : ∀ i ≤ s, h i = g i) : bills h j s = bills g j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [bills,bills]
    refine sum_congr rfl ?_
    intro i hi
    rw [eq i (by simp at hi;omega), ih _ (fun v hv => eq v (by omega))]

theorem free_only (h : ℕ → ℕ) (zero : h 0 = 1) (j : ℕ) : bills h j 0 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [bills, zero, ih]

theorem last_bin (h g : ℕ → ℕ) (j s d : ℕ) (pos : 0 < s)
    (ha : h 0 = 1) (hg : g 0 = 1) (eq : ∀ i < s, h i = g i)
    (edge : h s = g s + d) : bills h j s = bills g j s + j*d := by
  induction j with
  | zero => simp [bills]
  | succ j ih =>
    rw [bills,bills,sum_range_succ,sum_range_succ,Nat.sub_self,
      free_only h ha,free_only g hg,edge]
    have middle :
        (∑ i ∈ range s, h i*bills h j (s-i)) =
        (∑ i ∈ range s, g i*bills g j (s-i)) + j*d := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      rw [sum_range_succ',sum_range_succ']
      have a :
          (∑ i ∈ range m, h (i+1)*bills h j (m+1-(i+1))) =
          ∑ i ∈ range m, g (i+1)*bills g j (m+1-(i+1)) := by
        apply sum_congr rfl
        intro i hi
        simp only [mem_range] at hi
        rw [eq (i+1) (by omega),prefix_bills h g j _ (fun i hi => eq i (by omega))]
      rw [a,Nat.sub_zero,ha,hg,ih]
      ring
    rw [middle]
    ring

end Observables
