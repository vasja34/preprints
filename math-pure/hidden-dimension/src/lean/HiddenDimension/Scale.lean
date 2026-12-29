module

public import HiddenDimension.Realization
public import Mathlib.Basic.Real.Basic

@[expose] public section

/- The complete record has the terminal singles as its last column.
   Above the diagonal, all measurements are prescribed at the same time. -/
namespace FullTable
open FlagRanks Module Atoms
abbrev Sheet := ℕ → ℕ → ℝ

def mass (t : Sheet) (i j : ℕ) :=
  t i (j+1) - t (i+1) (j+1) - (t i j - t (i+1) j)

def Feasible (n : ℕ) (t : Sheet) : Prop :=
  (∀ i j, j ≤ i → i ≤ n → t i j = 0) ∧
  t 0 n = 1/2 ∧
  (∀ i j : Fin n, 0 ≤ mass t i j) ∧
  ∀ j : Fin n, (∑ i : Fin n, mass t i j) ≤ 2 * ∑ b : Fin n, mass t j b

def Clears (n d : ℕ) (t : Sheet) : Prop :=
  ∀ i j, i ≤ n → j ≤ n → ∃ z : ℤ, (z:ℝ) = d * t i j

def OneSpace (K : Type) [Field K] (n d : ℕ) (t : Sheet) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V),
    0 < d ∧ finrank K V = d ∧ ∃ A B C : ℕ → Submodule K V, Exact n A B C ∧
      ∀ i j, i ≤ n → j ≤ n → (table A B C i j : ℝ) = d * t i j

variable {n d : ℕ} {t : Sheet}

theorem count_mass (f : Feasible n t) (u : Clears n d t) (i j : Fin n) :
    ∃ z : ℕ, (z : ℝ) = d * mass t i j := by
  obtain ⟨a,e₁⟩ := u i (j+1) (by omega) (by omega)
  obtain ⟨b,e₂⟩ := u (i+1) (j+1) (by omega) (by omega)
  obtain ⟨c,e₃⟩ := u i j (by omega) (by omega)
  obtain ⟨g,e₄⟩ := u (i+1) j (by omega) (by omega)
  let z := a-b-(c-g)
  have e : (z:ℝ) = d * mass t i j := by
    unfold z mass
    push_cast
    rw [e₁,e₂,e₃,e₄,mul_sub, mul_sub, mul_sub]
  have pos : 0 ≤ (z:ℝ) := e.symm ▸ mul_nonneg (Nat.cast_nonneg _) (f.2.2.1 i j)
  have hz : 0 ≤ z := by exact_mod_cast pos
  exact ⟨z.toNat,by rw [← e,← Int.cast_natCast,Int.toNat_of_nonneg hz]⟩

theorem legal_counts (f : Feasible n t) {m : Counts n}
    (h : ∀ i j, (m i j : ℝ) = d * mass t i j) : Legal 2 m := by
  constructor
  · intro i j lt
    have z := h i j
    unfold mass at z
    rw [f.1 i (j+1) (by omega) (by omega), f.1 (i+1) (j+1) (by omega) (by omega),
      f.1 i j (by omega) (by omega), f.1 (i+1) j (by omega) (by omega)] at z
    simpa using z
  · intro j
    have g := mul_le_mul_of_nonneg_left (f.2.2.2 j) (Nat.cast_nonneg (α:=ℝ) d)
    rw [Finset.mul_sum, mul_left_comm, Finset.mul_sum] at g
    simp only [← h] at g
    exact_mod_cast g

theorem match_cells {t' : ℕ → ℕ → ℤ}
    (f : Feasible n t) (z : ∀ i j, j ≤ i → i ≤ n → t' i j = 0)
    (h : ∀ i j : Fin n, (cell t' i j : ℝ) = d * mass t i j)
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : (t' i j : ℝ) = d * t i j := by
  have step (a b : ℕ) (ha : a < n) (hb : b ≤ n) :
      (t' a b : ℝ) - t' (a+1) b = d * (t a b - t (a+1) b) := by
    induction b with
    | zero =>
      rw [z a 0 (by omega) (by omega),z (a+1) 0 (by omega) ha,
         f.1 a 0 (by omega) (by omega),f.1 (a+1) 0 (by omega) ha]
      simp
    | succ b ih =>
      have p := h ⟨a,ha⟩ ⟨b,hb⟩
      simp only [cell,mass] at p
      push_cast at p
      linarith [ih (by omega)]
  have r := Finset.sum_congr (s₁:=Finset.range i) rfl
    (fun a ha => step a j (lt_of_lt_of_le (Finset.mem_range.mp ha) hi) hj)
  have s := Finset.sum_congr (s₁:=Finset.range n) rfl
    (fun a ha => step a j (Finset.mem_range.mp ha) hj)
  rw [Finset.sum_range_sub' (fun a => (t' a j : ℝ)),
      ← Finset.mul_sum, Finset.sum_range_sub' (fun a => t a j)] at r s
  rw [z n j hj le_rfl, f.1 n j hj le_rfl, Int.cast_zero] at s
  linarith

theorem dimension_criterion (K : Type) [Field K] (f : Feasible n t) (hd : 0 < d) :
    OneSpace K n d t ↔ Clears n d t := by
  constructor
  · rintro ⟨_,_,_,_,_,_,A,B,C,_,h⟩ i j hi hj
    exact ⟨_,h i j hi hj⟩
  · intro u
    choose m hm using count_mass f u
    obtain ⟨A,B,C,h,_,e⟩ := realize K m (legal_counts f hm)
    have v := match_cells (t':=table A B C) (d:=d) f (table_vanish h)
      (fun i j => by rw [e,Int.cast_natCast,hm])
    have cen := v 0 n (by omega) le_rfl
    rw [terminal_column h,f.2.1] at cen
    have dim : (finrank K (Space K m) : ℝ) = (d : ℝ) := by
      have a : (2:ℝ) * FlagRanks.rank (C 0) = finrank K (Space K m) := by
        exact_mod_cast central_half h
      linarith
    exact ⟨Space K m,inferInstance,inferInstance,inferInstance,hd,by exact_mod_cast dim,A,B,C,h,v⟩

end FullTable
