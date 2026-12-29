module

public import CopulaIntervals.Words

@[expose] public section

namespace OrderSeven
open Prefix

/-- Twice the top corner of the two-parameter square. -/
def peak (i j : ℕ) : ℤ := if i = 5 ∧ j = 2 then 4 else twice i j

def Encloses (a b : Table) : Prop :=
  ∀ i j, i ≤ 7 → j ≤ 7 → 2*a i j ≤ peak i j ∧ peak i j ≤ 2*b i j

def Opens (a b : Table) : Prop :=
  1 ≤ b 1 1 ∨
  a 1 4 ≤ 0 ∨
  a 2 2 ≤ 0 ∨
  2 ≤ b 2 3 ∨
  2 ≤ b 3 2 ∨
  a 3 4 ≤ 1 ∨
  a 3 6 ≤ 2 ∨
  a 4 1 ≤ 0 ∨
  a 4 3 ≤ 1 ∨
  4 ≤ b 4 5 ∨
  4 ≤ b 5 4 ∨
  a 5 5 ≤ 3 ∨
  a 6 3 ≤ 2 ∨
  6 ≤ b 6 6 ∨
  (3 ≤ b 4 3 ∧ a 2 5 ≤ 1) ∨
  (3 ≤ b 3 4 ∧ a 5 2 ≤ 1)

def HasPermutation (a b : Table) : Prop :=
  ∃ p : List ℕ, p.Perm columns ∧ Within 7 a b (counts p)

def WordCheck (p : List ℕ) (r : List (ℕ × ℕ × ℤ)) : Prop :=
  p.Perm columns ∧ ∀ i ∈ List.range 8, ∀ j ∈ List.range 8,
   ((i,j,count p i j) ∈ r ∨
     (peak i j ≤ 2*count p i j+1 ∧ 2*count p i j ≤ peak i j+1))

def Allowed (a b : Table) (t : ℕ × ℕ × ℤ) : Prop :=
  a t.1 t.2.1 ≤ t.2.2 ∧ t.2.2 ≤ b t.1 t.2.1

theorem use_word {a b : Table} (h : Encloses a b) (p : List ℕ)
    (r : List (ℕ × ℕ × ℤ)) (cert : WordCheck p r)
    (allow : ∀ t ∈ r, Allowed a b t) : HasPermutation a b := by
  refine ⟨p, cert.1, ?_⟩
  intro i j hi hj
  have ok : a i j ≤ count p i j ∧ count p i j ≤ b i j := by
    rcases cert.2 i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega)) with k | k
    · exact allow _ k
    · have q := h i j hi hj
      omega
  unfold counts
  exact_mod_cast ok

set_option maxHeartbeats 5000000 in
theorem repair_words (a b : Table) (h : Encloses a b) (gate : Opens a b) :
    HasPermutation a b := by
  rcases gate with r | r | r | r | r | r | r | r | r | r | r | r | r | r | r | r
  · apply use_word h [1,5,3,6,2,7,4] [(1,1,1)] (by unfold WordCheck; decide)
    have t11 := h 1 1 (by decide) (by decide)
    rw [show peak 1 1 = 0 from by decide] at t11
    simp [Allowed]
    omega
  · apply use_word h [5,1,3,6,2,7,4] [(1,4,0)] (by unfold WordCheck; decide)
    have t14 := h 1 4 (by decide) (by decide)
    rw [show peak 1 4 = 2 from by decide] at t14
    simp [Allowed]
    omega
  · apply use_word h [3,5,1,6,2,7,4] [(2,2,0)] (by unfold WordCheck; decide)
    have t22 := h 2 2 (by decide) (by decide)
    rw [show peak 2 2 = 2 from by decide] at t22
    simp [Allowed]
    omega
  · apply use_word h [3,1,5,6,2,7,4] [(2,3,2)] (by unfold WordCheck; decide)
    have t23 := h 2 3 (by decide) (by decide)
    rw [show peak 2 3 = 2 from by decide] at t23
    simp [Allowed]
    omega
  · apply use_word h [2,5,1,6,3,7,4] [(3,2,2)] (by unfold WordCheck; decide)
    have t32 := h 3 2 (by decide) (by decide)
    rw [show peak 3 2 = 2 from by decide] at t32
    simp [Allowed]
    omega
  · apply use_word h [2,5,6,1,3,7,4] [(3,4,1)] (by unfold WordCheck; decide)
    have t34 := h 3 4 (by decide) (by decide)
    rw [show peak 3 4 = 4 from by decide] at t34
    simp [Allowed]
    omega
  · apply use_word h [2,4,7,1,5,3,6] [(3,6,2)] (by unfold WordCheck; decide)
    have t36 := h 3 6 (by decide) (by decide)
    rw [show peak 3 6 = 6 from by decide] at t36
    simp [Allowed]
    omega
  · apply use_word h [2,5,3,6,1,7,4] [(4,1,0)] (by unfold WordCheck; decide)
    have t41 := h 4 1 (by decide) (by decide)
    rw [show peak 4 1 = 2 from by decide] at t41
    simp [Allowed]
    omega
  · apply use_word h [4,1,5,7,2,3,6] [(4,3,1)] (by unfold WordCheck; decide)
    have t43 := h 4 3 (by decide) (by decide)
    rw [show peak 4 3 = 4 from by decide] at t43
    simp [Allowed]
    omega
  · apply use_word h [2,4,5,1,7,3,6] [(4,5,4)] (by unfold WordCheck; decide)
    have t45 := h 4 5 (by decide) (by decide)
    rw [show peak 4 5 = 6 from by decide] at t45
    simp [Allowed]
    omega
  · apply use_word h [2,4,6,1,3,7,5] [(5,4,4)] (by unfold WordCheck; decide)
    have t54 := h 5 4 (by decide) (by decide)
    rw [show peak 5 4 = 6 from by decide] at t54
    simp [Allowed]
    omega
  · apply use_word h [2,4,6,1,7,3,5] [(5,5,3)] (by unfold WordCheck; decide)
    have t55 := h 5 5 (by decide) (by decide)
    rw [show peak 5 5 = 8 from by decide] at t55
    simp [Allowed]
    omega
  · apply use_word h [2,4,6,1,5,7,3] [(6,3,2)] (by unfold WordCheck; decide)
    have t63 := h 6 3 (by decide) (by decide)
    rw [show peak 6 3 = 6 from by decide] at t63
    simp [Allowed]
    omega
  · apply use_word h [2,4,6,1,5,3,7] [(6,6,6)] (by unfold WordCheck; decide)
    have t66 := h 6 6 (by decide) (by decide)
    rw [show peak 6 6 = 10 from by decide] at t66
    simp [Allowed]
    omega
  · apply use_word h [2,6,3,1,5,7,4] [(4,3,3),(2,5,1)] (by unfold WordCheck; decide)
    have t43 := h 4 3 (by decide) (by decide)
    rw [show peak 4 3 = 4 from by decide] at t43
    have t25 := h 2 5 (by decide) (by decide)
    rw [show peak 2 5 = 4 from by decide] at t25
    simp [Allowed]
    omega
  · apply use_word h [4,1,3,7,5,2,6] [(3,4,3),(5,2,1)] (by unfold WordCheck; decide)
    have t34 := h 3 4 (by decide) (by decide)
    rw [show peak 3 4 = 4 from by decide] at t34
    have t52 := h 5 2 (by decide) (by decide)
    rw [show peak 5 2 = 4 from by decide] at t52
    simp [Allowed]
    omega

end OrderSeven
