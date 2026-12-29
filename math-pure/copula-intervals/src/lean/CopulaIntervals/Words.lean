module

public import CopulaIntervals.Family
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.TakeDrop

@[expose] public section

namespace OrderSeven
open Prefix

def columns : List ℕ := [1,2,3,4,5,6,7]

def count (p : List ℕ) (i j : ℕ) : ℤ := ((p.take i).countP fun c => decide (c ≤ j) : ℕ)

noncomputable def counts (p : List ℕ) (i j : ℕ) : ℝ := (count p i j : ℝ)

theorem perm_counts (p : List ℕ) (hp : p.Perm columns) : RealCopula 7 (counts p) := by
  have hlen : p.length = 7 := hp.length_eq
  have labels (i x : ℕ) (hx : x ∈ p.take i) : 0 < x ∧ x ≤ 7 := by
    have y := hp.mem_iff.mp (List.mem_of_mem_take hx)
    simp [columns] at y
    omega
  constructor
  · intro i hi
    have z : (p.take i).countP (fun c => decide (c ≤ 0)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      simpa using (ne_of_gt (labels i x hx).1)
    have t : (p.take i).countP (fun c => decide (c ≤ 7)) = i := by
      rw [List.countP_eq_length.mpr (fun x hx => decide_eq_true (labels i x hx).2)]
      simp [hlen, min_eq_left hi]
    have b : (p.take 7).countP (fun c => decide (c ≤ i)) = i := by
      rw [List.take_of_length_le (by omega : p.length ≤ 7), hp.countP_eq]
      interval_cases i <;> decide
    unfold counts count
    rw [z, t, b]
    simp
  apply cells_suffice
  intro i j hi hj
  have y : i < p.length := by omega
  suffices count p i (j+1) + count p (i+1) j ≤ count p i j + count p (i+1) (j+1) by
    unfold counts
    exact_mod_cast this
  simp only [count, List.take_succ_eq_append_getElem y, List.countP_append,
    List.countP_singleton, decide_eq_true_eq]
  split_ifs <;> omega

theorem words_average :
    ([4,1,3,7,5,2,6] : List ℕ).Perm columns ∧
    ([2,5,6,1,3,7,4] : List ℕ).Perm columns ∧
    (∀ i j, i ≤ 7 → j ≤ 7 →
      count [4,1,3,7,5,2,6] i j + count [2,5,6,1,3,7,4] i j = twice i j) := by
  refine ⟨by decide, by decide, ?_⟩
  intro i j h k
  interval_cases i <;> interval_cases j <;> decide

theorem parents_miss :
    ¬ Fits (count [4,1,3,7,5,2,6]) 1 ∧ ¬ Fits (count [2,5,6,1,3,7,4]) 1 := by
  constructor
  · intro h
    exact (by decide : ¬ count [4,1,3,7,5,2,6] 3 4 ≤ 1 * hi 3 4)
      (h 3 4 (by decide) (by decide)).2
  · intro h
    exact (by decide : ¬ 1 * lo 3 4 ≤ count [2,5,6,1,3,7,4] 3 4)
      (h 3 4 (by decide) (by decide)).1

theorem exclude_permutation :
    ¬ ∃ p : List ℕ, p.Perm columns ∧ Within 7 lo hi (counts p) := by
  rintro ⟨p,h,g⟩
  have t := every_real_value (counts p) (perm_counts p h) g
  have e : 2 * (count p 3 3 : ℝ) = 3 := by unfold counts at t; linarith
  have k : 2 * count p 3 3 = 3 := by exact_mod_cast e
  omega

end OrderSeven
