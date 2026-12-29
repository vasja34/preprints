module

public import HiddenDimension.Geometry
public import HiddenDimension.Tail

@[expose] public section

namespace FlagRanks
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def reading (C A B : Submodule K V) (last : ℤ) : Tail.Row :=
  ⟨rank C, rank A, rank B, rank (C ⊓ A), rank (C ⊓ B), last⟩

noncomputable def observation (A B C : ℕ → Submodule K V) : ℕ → Tail.Row
  | 0 => reading (C 0) (A 0) (B 0) (rank (A 0 ⊓ B 0))
  | j+1 => reading (C (j+1)) (A (j+1)) (B (j+1)) (table A B C j (j+1))

/-- The index j denotes the last cut, so j+1 levels are used. -/
noncomputable def score (A B C : ℕ → Submodule K V) : ℕ → ℤ
  | 0 => Tail.signed (observation A B C 0) - finrank K V
  | j+1 => score A B C j + Tail.signed (observation A B C (j+1)) - 2 * finrank K V

variable [FiniteDimensional K V]

theorem reading_pairs (C A B : Submodule K V) (t : ℤ) (ht : 0 ≤ t) :
    Tail.Pairs (finrank K V) (reading C A B t) :=
  ⟨rank_ge _,rank_ge _,ht,pair_bound C A,pair_bound C B⟩

theorem reads_from_spaces (A B C : ℕ → Submodule K V) (j : ℕ) :
    Tail.Reads (finrank K V) (j+1) (rank (C j)) (score A B C j) := by
  induction j with
  | zero =>
    exact .first (observation A B C 0)
      ⟨reading_pairs _ _ _ _ (rank_ge _), pair_bound _ _⟩
  | succ j ih =>
    exact .next (observation A B C (j+1)) ih
      ⟨reading_pairs _ _ _ _ (rank_ge _), triple_bound _ _ _⟩

theorem pointwise (A B C : ℕ → Submodule K V) (j : ℕ) :
    (2:ℤ)^(j+1)*score A B C j ≤
        if (finrank K V : ℤ) ≥ (2:ℤ)^(j+1) then (finrank K V : ℤ) else 0 :=
  Tail.bound (reads_from_spaces A B C j)

theorem normalized (A B C : ℕ → Submodule K V) (j : ℕ) (h : 0 < finrank K V) :
    (2:ℝ)^(j+1)*((score A B C j : ℝ)/finrank K V) ≤
        if (2:ℕ)^(j+1) ≤ finrank K V then (1 : ℝ) else 0 := by
  have p := pointwise A B C j
  have hd : (0:ℝ) < finrank K V := by exact_mod_cast h
  rw [← mul_div_assoc, div_le_iff₀ hd]
  split
  · rename_i big
    have u : (finrank K V : ℤ) ≥ (2:ℤ)^(j+1) := by exact_mod_cast big
    rw [ite_eq_left u] at p
    rw [one_mul]
    exact_mod_cast p
  · rename_i small
    have u : ¬ (finrank K V : ℤ) ≥ (2:ℤ)^(j+1) := by exact_mod_cast small
    rw [ite_eq_right u] at p
    rw [zero_mul]
    exact_mod_cast p

end FlagRanks
