module

public import HiddenDimension.Padding

@[expose] public section

namespace LastCut
open FullTable Atoms FlagRanks Finset Module
variable {n k : ℕ} {t : Sheet}

theorem equal_sheets {u : Sheet} (f : Feasible n t)
    (zero : ∀ i j, j ≤ i → i ≤ n → u i j = 0)
    (h : ∀ i j : Fin n, mass u i j = mass t i j)
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : u i j = t i j := by
  have step (a b : ℕ) (ha : a < n) (hb : b ≤ n) :
      u a b - u (a+1) b = t a b - t (a+1) b := by
    induction b with
    | zero =>
      rw [zero a 0 (by omega) (by omega),zero (a+1) 0 (by omega) ha,
         f.1 a 0 (by omega) (by omega),f.1 (a+1) 0 (by omega) ha]
    | succ b ih =>
      have p := h ⟨a,ha⟩ ⟨b,hb⟩
      simp only [mass] at p
      linarith [ih (by omega)]
  have v := sum_congr (s₁:=range i) rfl
    (fun a ha => step a j (lt_of_lt_of_le (mem_range.mp ha) hi) hj)
  have s := sum_congr (s₁:=range n) rfl
    (fun a ha => step a j (mem_range.mp ha) hj)
  rw [sum_range_sub' (fun a => u a j),sum_range_sub' (fun a => t a j)] at v s
  rw [zero n j hj le_rfl,f.1 n j hj le_rfl] at s
  linarith

abbrev Family (K : Type) [Field K] (m : Fin k → Counts n) :=
  ∀ u, ℕ → Submodule K (Space K (m u))

theorem marginal {K : Type} [Field K] {m : Fin k → Counts n}
    {A B C : Family K m} {w : Fin k → ℝ}
    (f : Feasible n t) (h : ∀ s, Exact n (A s) (B s) (C s))
    (cells : ∀ i j : Fin n, (∑ s, w s * ((cell (table (A s) (B s) (C s)) i j:ℝ) /
      (finrank K (Space K (m s)):ℝ))) = mass t i j)
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    (∑ s, w s * ((table (A s) (B s) (C s) i j:ℝ) /
      (finrank K (Space K (m s)):ℝ))) = t i j := by
  let u : Sheet := fun a b => ∑ s, w s * ((table (A s) (B s) (C s) a b:ℝ) /
    (finrank K (Space K (m s)):ℝ))
  refine equal_sheets (u := u) f ?_ ?_ i j hi hj
  · intro a b ba an
    exact sum_eq_zero fun s _ => by simp [table_vanish (h s) a b ba an]
  · intro a b
    rw [← cells]
    unfold mass u
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    unfold cell
    push_cast
    simp only [sub_div,mul_sub]

theorem finite_law (K : Type) [Field K] (f : Feasible n t) :
    ∃ (k : ℕ) (m : Fin k → Counts n) (w : Fin k → ℝ) (A B C : Family K m),
      (∀ s, 0 < w s) ∧ (∑ s, w s) = 1 ∧
      (∀ s, 0 < finrank K (Space K (m s)) ∧ Exact n (A s) (B s) (C s)) ∧
      (∀ i j, i ≤ n → j ≤ n → ∑ s, w s * ((table (A s) (B s) (C s) i j:ℝ) /
        (finrank K (Space K (m s)):ℝ)) = t i j) ∧
      (∑ s, if 2^n ≤ finrank K (Space K (m s)) then w s else 0) = tariff n t ∧
      k ≤ (active (pad (data n t))).card := by
  obtain ⟨g,v⟩ := from_sheet f
  obtain ⟨k,a,u,s,b⟩ := g.decompose
  choose m l val sizeA using (fun i => (s.trees i).counts)
  choose A B C cert using (fun i => realize K (m i) (l i))
  have pos (i : Fin k) : 0 < volume (a i) := (s.trees i).size_pos (s.trees i).nonzero
  have eq (i : Fin k) : (finrank K (Space K (m i)):ℝ) = volume (a i) := by
    rw [size,sizeA]
  let w := fun i => u i * volume (a i)
  refine ⟨k,m,w,A,B,C,fun i => mul_pos (s.pos i) (pos i),s.total.trans v,?_,?_,?_,b⟩
  · intro i
    have p : 0 < (finrank K (Space K (m i)):ℝ) := by rw [eq]; exact pos i
    exact ⟨by exact_mod_cast p,(cert i).1⟩
  · refine marginal f (fun i => (cert i).1) ?_
    intro i j
    have z := s.cells i.succ j.succ
    rw [pad_inside] at z
    change _ = data n t i j
    rw [← z]
    apply sum_congr rfl
    intro b _
    unfold w
    rw [eq,(cert b).2.2 i j,Int.cast_natCast,val]
    rw [mul_assoc,mul_div_cancel₀ _ (pos b).ne']
    rfl
  · unfold tariff
    rw [← s.price]
    apply sum_congr rfl
    intro i _
    have p : 2^n ≤ finrank K (Space K (m i)) ↔ dyad n ≤ volume (a i) := by
      rw [← eq]
      unfold dyad
      exact_mod_cast Iff.rfl
    simp only [p,w]

end LastCut
