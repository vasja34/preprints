module

public import HiddenDimension.Double

@[expose] public section

namespace Atoms
open FlagRanks Opposite Module
variable {n : ℕ}

def readout (m : Counts n) (i j : ℕ) : ℤ :=
  ∑ a, ∑ b, if i ≤ a.val ∧ b.val < j then (m a b : ℤ) else 0

theorem invert (m : Counts n) (i j : Fin n) :
    cell (readout m) i j = m i j := by
  unfold cell readout
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  conv_rhs => rw [← Fintype.sum_ite_eq i (fun a => (m a j : ℤ))]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  have q : (if i = a then (m a j : ℤ) else 0) =
      ∑ b, if i = a ∧ j = b then (m a b : ℤ) else 0 := by
    by_cases h : i = a
    · simp [h]
    · simp [h]
  rw [q]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> omega

abbrev Space (K : Type*) (m : Counts n) := (Atom m → K) × (Atom m → K)

theorem size (K : Type*) [Field K] (m : Counts n) :
    finrank K (Space K m) = 2 * ∑ i, ∑ j, m i j := by
  unfold Space Atom
  rw [finrank_prod,finrank_pi,two_mul]
  simp only [Fintype.card_sigma,Fintype.card_fin]

theorem realize (K : Type*) [Field K] (m : Counts n) (l : Legal 2 m) :
    ∃ A B C : ℕ → Submodule K (Space K m), Exact n A B C ∧
      (∀ i j : ℕ, i ≤ n → j ≤ n → table A B C i j = readout m i j) ∧
      ∀ i j : Fin n, cell (table A B C) i j = m i j := by
  have p := prescribed K m l
  obtain ⟨Y,y⟩ := (simultaneous (by decide : 0 < 2) p).mpr (admissible K m l)
  obtain ⟨A,B,C,h,k⟩ := DoubleSpace.chart p y
  have t (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      table A B C i j = readout m i j := by
    rw [k i j hi hj]
    unfold FlagRanks.rank lose gain readout
    rw [cap_block, block_dim]
    push_cast
    rfl
  refine ⟨A,B,C,h,t,fun i j => ?_⟩
  rw [← invert m i j]
  unfold cell
  rw [t _ _ (by omega) (by omega),t _ _ (by omega) (by omega),
      t _ _ (by omega) (by omega),t _ _ (by omega) (by omega)]

theorem required (m : Counts n) {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {A B C : ℕ → Submodule K V} (h : Exact n A B C)
    (z : ∀ i j : Fin n, cell (table A B C) i j = m i j) : Legal 2 m := by
  constructor
  · intro i j lt
    have u := z i j
    rw [triangular h lt i.isLt] at u
    omega
  · intro j
    have e := col_capacity h j j.isLt
    rw [← Fin.sum_univ_eq_sum_range (fun i => cell (table A B C) i j),
      ← Fin.sum_univ_eq_sum_range (fun i => cell (table A B C) j i)] at e
    simp only [z] at e
    exact_mod_cast e

theorem cells_iff (K : Type*) [Field K] (m : Counts n) :
    (∃ A B C : ℕ → Submodule K (Space K m), Exact n A B C ∧
      ∀ i j : Fin n, cell (table A B C) i j = m i j) ↔ Legal 2 m := by
  constructor
  · rintro ⟨A,B,C,h,t⟩
    exact required m h t
  · intro l
    obtain ⟨A,B,C,h,_,t⟩ := realize K m l
    exact ⟨A,B,C,h,t⟩

end Atoms
