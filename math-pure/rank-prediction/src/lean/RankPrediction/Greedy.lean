module

public import RankPrediction.Reciprocal

@[expose] public section
noncomputable section
namespace RankPrediction

def admissible (grid : Set ℝ) (limit a b : ℝ) :=
  ∀ x ∈ grid, a ≤ x → x ≤ b → tent a b x ≤ limit

def plan (grid : Set ℝ) (limit : ℝ) (s : ℕ → ℝ) :=
  s 0 = 0 ∧ ∀ n : ℕ, s (n+1) ∈ grid ∧ s n ≤ s (n+1) ∧ s (n+1) ≤ 1 ∧
    (s n < 1 → s n < s (n+1) ∧ admissible grid limit (s n) (s (n+1)))

def furthest (grid : Set ℝ) (limit : ℝ) (s : ℕ → ℝ) :=
  ∀ n : ℕ, ∀ y ∈ grid, s n < y → y ≤ 1 → admissible grid limit (s n) y → y ≤ s (n+1)

def paid (s : ℕ → ℝ) (i : ℕ) := if s i < 1 then 1 / s (i+1) else 0

variable {g : Set ℝ} {ε : ℝ} {s t : ℕ → ℝ}

theorem later_node (hs : plan g ε s) (ht : plan g ε t) (far : furthest g ε s)
    (n : ℕ) : t n ≤ s n := by
  induction n with
  | zero => rw [ht.1, hs.1]
  | succ n ih =>
    rcases ht.2 n with ⟨mem, _, hi, ok⟩
    by_cases cross : s n < t (n+1)
    · apply far n _ mem cross hi
      intro x hx h₁ h₂
      have old := (ok (lt_of_le_of_lt ih (lt_of_lt_of_le cross hi))).2
      exact (trim_left ih cross).trans (old x hx (ih.trans h₁) h₂)
    · exact (le_of_not_gt cross).trans (hs.2 n).2.1

theorem pos_first (ha : plan g ε s) (n : ℕ) : 0 < s (n+1) := by
  induction n with
  | zero =>
    have h := (ha.2 0).2.2.2 (by rw [ha.1]; norm_num)
    rw [ha.1] at h
    exact h.1
  | succ n ih => exact ih.trans_le (ha.2 (n+1)).2.1

theorem greedy_price (hs : plan g ε s) (ht : plan g ε t) (far : furthest g ε s)
    (n : ℕ) : ∑ i ∈ Finset.range n, paid s i ≤ ∑ i ∈ Finset.range n, paid t i := by
  apply Finset.sum_le_sum
  intro i _
  unfold paid
  by_cases h : s i < 1
  · have hit : t i < 1 := lt_of_le_of_lt (later_node hs ht far i) h
    rw [ite_eq_left h, ite_eq_left hit, div_le_div_iff₀ (pos_first hs i) (pos_first ht i)]
    simpa using later_node hs ht far (i+1)
  · rw [ite_eq_right h]
    split
    · exact div_nonneg (by norm_num) (pos_first ht i).le
    · exact le_rfl

theorem finishes (hs : plan g ε s) (ht : plan g ε t) (far : furthest g ε s)
    (n : ℕ) (h : t (n+1) = 1) : s (n+1) = 1 := by
  have q := later_node hs ht far (n+1)
  rw [h] at q
  exact le_antisymm (hs.2 n).2.2.1 q

end RankPrediction
