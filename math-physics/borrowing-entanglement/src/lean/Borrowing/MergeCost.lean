module

public import Borrowing.MergeLabels

@[expose] public section

/-! An exact count of comparator calls for the binary merge recursion.
Space counts live record slots, keeping a parent sequence while sorting each half
and retaining the first sorted output in place of its unsorted half. -/
noncomputable section
namespace Borrowing
variable {α : Type*} (le : α → α → Bool)

def mergeCalls : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    if le x y then mergeCalls xs (y :: ys) + 1 else mergeCalls (x :: xs) ys + 1

theorem merge_bound (xs ys : List α) :
    mergeCalls le xs ys ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [mergeCalls]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeCalls]
    | cons y ys ih' =>
      rw [mergeCalls]
      specialize ih (y :: ys)
      simp only [List.length_cons] at *
      split <;> omega

def mergeTree : ℕ → List α → List α × ℕ
  | 0, xs => (xs,0)
  | d+1, xs =>
    if xs.length ≤ 1 then (xs,0) else
    let h := (xs.length+1)/2
    let l := mergeTree d (xs.take h)
    let r := mergeTree d (xs.drop h)
    (l.1.merge r.1 le,l.2+r.2+mergeCalls le l.1 r.1)

theorem tiny_merge (xs : List α) (h : xs.length ≤ 1) : xs.mergeSort le = xs := by
  cases xs with
  | nil => simp
  | cons x xs =>
    have ht : xs = [] := by simpa using h
    simp [ht]

theorem merge_tree_cost (d : ℕ) (xs : List α) (h : xs.length ≤ 2^d) :
    (mergeTree le d xs).1 = xs.mergeSort le ∧
    (mergeTree le d xs).2 ≤ xs.length*d := by
  induction d generalizing xs with
  | zero => simp [mergeTree,tiny_merge le xs (by simpa using h)]
  | succ d ih =>
    by_cases h0 : xs.length ≤ 1
    · simp only [mergeTree,ite_eq_left h0,tiny_merge le xs h0,Nat.zero_le,and_self]
    let l := xs.take ((xs.length+1)/2)
    let r := xs.drop ((xs.length+1)/2)
    have hl : l.length = (xs.length+1)/2 := by simp only [l,List.length_take]; omega
    have hr : r.length = xs.length/2 := by simp only [r,List.length_drop]; omega
    rw [pow_succ] at h
    obtain ⟨h1,h2⟩ := ih l (by omega)
    obtain ⟨h3,h4⟩ := ih r (by omega)
    rw [mergeTree,ite_eq_right h0]
    change ((mergeTree le d l).1.merge (mergeTree le d r).1 le = _) ∧
      (mergeTree le d l).2+(mergeTree le d r).2+
        mergeCalls le (mergeTree le d l).1 (mergeTree le d r).1 ≤ _
    rw [h1,h3,← List.mergeSort_append _ _ (by omega) (by omega),show l++r = xs from
      List.take_append_drop _ _]
    refine ⟨rfl,?_⟩
    have hm := merge_bound le (l.mergeSort le) (r.mergeSort le)
    rw [List.length_mergeSort,List.length_mergeSort] at hm
    have ht := add_le_add (add_le_add h2 h4) hm
    rwa [← Nat.add_mul,show l.length+r.length=xs.length by omega,← Nat.mul_succ] at ht

def sortSlots : ℕ → ℕ → ℕ
  | 0, n => n
  | d+1, n => if n ≤ 1 then n else
    max (2*n) (n + max (sortSlots d ((n+1)/2)) (sortSlots d (n/2)))

theorem sort_space (d n : ℕ) : sortSlots d n ≤ 4*n := by
  induction d generalizing n with
  | zero => rw [sortSlots]; omega
  | succ d ih =>
    rw [sortSlots]
    have h1 := ih ((n+1)/2)
    have h2 := ih (n/2)
    split <;> omega

theorem sorted_budget {n : ℕ} (f : Fin n → ℝ) :
    let output := mergeTree (precedes f) (Nat.clog 2 n) (List.ofFn (id : Fin n → Fin n))
    output.1 = List.ofFn (Tuple.sortDesc f) ∧
    output.2 ≤ n * Nat.clog 2 n ∧ sortSlots (Nat.clog 2 n) n ≤ 4*n := by
  have h := merge_tree_cost (precedes f) (Nat.clog 2 n) (List.ofFn (id : Fin n → Fin n))
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) n)
  rw [merge_labels,List.length_ofFn] at h
  exact ⟨h.1,h.2,sort_space _ _⟩

end Borrowing
