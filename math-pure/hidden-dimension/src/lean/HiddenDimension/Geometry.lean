module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/- The rank inequalities are derived here from actual subspaces. Cell i,j
   in this module is cell (i+1,j+1) in the printed triangular array. -/
namespace FlagRanks
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

noncomputable def rank (s : Submodule K V) : ℤ := finrank K s

omit [FiniteDimensional K V] in
theorem rank_ge (s : Submodule K V) : 0 ≤ rank s := Int.natCast_nonneg _

theorem rank_le {s t : Submodule K V} (h : s ≤ t) : rank s ≤ rank t := by
  unfold rank
  exact_mod_cast Submodule.finrank_mono h

theorem rank_univ (s : Submodule K V) : rank s ≤ (finrank K V : ℤ) := by
  unfold rank
  exact_mod_cast s.finrank_le

theorem rank_modular (s t : Submodule K V) :
    rank (s ⊔ t) + rank (s ⊓ t) = rank s + rank t := by
  unfold rank
  exact_mod_cast s.finrank_sup_add_finrank_inf_eq t

theorem rank_complement {s t : Submodule K V} (h : IsCompl s t) :
    rank s + rank t = (finrank K V : ℤ) := by
  unfold rank
  exact_mod_cast Submodule.finrank_add_eq_of_isCompl h

theorem pair_bound (s t : Submodule K V) :
    rank s + rank t - finrank K V ≤ rank (s ⊓ t) := by
  linarith [rank_modular s t, rank_univ (s ⊔ t)]

theorem triple_bound (s t u : Submodule K V) :
    rank s + rank t + rank u - 2 * finrank K V ≤ rank (s ⊓ (t ⊓ u)) := by
  linarith [pair_bound s (t ⊓ u), pair_bound t u]

theorem common_step {s t u v : Submodule K V} (hs : s ≤ u) (ht : t ≤ v) :
    rank (u ⊓ v) - rank (s ⊓ t) ≤ (rank u - rank s) + (rank v - rank t) := by
  linarith [rank_modular s t, rank_modular u v, rank_le (sup_le_sup hs ht)]

theorem mixed_positive {s t u v : Submodule K V} (hs : s ≤ u) (ht : t ≤ v) :
    rank (s ⊓ v) + rank (u ⊓ t) ≤ rank (s ⊓ t) + rank (u ⊓ v) := by
  have h : (s ⊓ v) ⊔ (u ⊓ t) ≤ u ⊓ v :=
    sup_le (inf_le_inf hs le_rfl) (inf_le_inf le_rfl ht)
  have k : (s ⊓ v) ⊓ (u ⊓ t) ≤ s ⊓ t :=
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  linarith [rank_modular (s ⊓ v) (u ⊓ t), rank_le h, rank_le k]

/-- The terminal cuts are included. A and B grow, C shrinks. -/
def Exact (n : ℕ) (A B C : ℕ → Submodule K V) : Prop :=
  Monotone A ∧ Monotone B ∧ Antitone C ∧
  (∀ i, i ≤ n → IsCompl (C i) (A i) ∧ IsCompl (C i) (B i)) ∧
  IsCompl (A 0) (B 0) ∧ A n = ⊤ ∧ B n = ⊤ ∧ C n = ⊥

noncomputable def table (A B C : ℕ → Submodule K V) (i j : ℕ) : ℤ :=
  rank (C i ⊓ (A j ⊓ B j))

def cell (t : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  t i (j+1) - t (i+1) (j+1) - (t i j - t (i+1) j)

variable {n : ℕ} {A B C : ℕ → Submodule K V}

theorem central_half (h : Exact n A B C) :
    2 * rank (C 0) = finrank K V := by
  obtain ⟨u,v⟩ := h.2.2.2.1 0 (Nat.zero_le n)
  linarith [rank_complement u, rank_complement v, rank_complement h.2.2.2.2.1]

omit [FiniteDimensional K V] in
theorem table_vanish (h : Exact n A B C) (i j : ℕ) (hj : j ≤ i) (hi : i ≤ n) :
    table A B C i j = 0 := by
  have z := (h.2.2.2.1 i hi).1.inf_eq_bot
  have u : C i ⊓ (A j ⊓ B j) ≤ C i ⊓ A i :=
    inf_le_inf le_rfl (inf_le_left.trans (h.1 hj))
  rw [z] at u
  unfold table rank
  rw [le_bot_iff.mp u, finrank_bot, Nat.cast_zero]

omit [FiniteDimensional K V] in
theorem terminal_column (h : Exact n A B C) (i : ℕ) :
    table A B C i n = rank (C i) := by
  obtain ⟨_,_,_,_,_,a,b,_⟩ := h
  simp [table, a, b]

theorem cell_nonnegative (h : Exact n A B C) (i j : ℕ) :
    0 ≤ cell (table A B C) i j := by
  have a := h.2.2.1 (Nat.le_succ i)
  have b := inf_le_inf (h.1 (Nat.le_succ j)) (h.2.1 (Nat.le_succ j))
  unfold cell table
  linarith [mixed_positive a b]

omit [FiniteDimensional K V] in
theorem triangular (h : Exact n A B C) {i j : ℕ} (k : j < i) (l : i < n) :
    cell (table A B C) i j = 0 := by
  unfold cell
  rw [table_vanish h i (j+1) k (by omega), table_vanish h (i+1) (j+1) (by omega) l,
      table_vanish h i j (by omega) (by omega), table_vanish h (i+1) j (by omega) l]
  rfl

end FlagRanks
