module

public import FlagResolution.GridTest
public import Mathlib.Data.Nat.Log

/-! # Repeated doubling and addition of one, with a bound on chain length -/

@[expose] public section
noncomputable section
namespace FlagResolution.Chains
open Finset

variable {s t : Steps} {N : ℕ}

theorem Reach.include_steps (r : Reach s N) (sub : s ⊆ t) : Reach t N := by
  induction r with
  | one => exact .one
  | add step _ _ a b => exact .add (sub step) a b

theorem Reach.keep_below (r : Reach s N) (sub : ∀ j ∈ s, j.1+j.2 ≤ N → j ∈ t) :
    Reach t N := by
  induction r with
  | one => exact .one
  | @add p q step _ _ a b =>
    exact .add (sub (p,q) step le_rfl) (a fun j hj h => sub j hj (by omega))
      (b fun j hj h => sub j hj (by omega))

theorem cost_lower (r : Reach s N) : N ≤ 2^s.card := by
  induction N using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases r with
    | one => exact Nat.one_le_two_pow
    | @add p q step a b =>
      have hp := a.pos
      have hq := b.pos
      let u := s.erase (p,q)
      have ap : Reach u p := a.keep_below fun j jh le =>
        mem_erase.mpr ⟨by rintro rfl; dsimp at le; omega,jh⟩
      have aq : Reach u q := b.keep_below fun j jh le =>
        mem_erase.mpr ⟨by rintro rfl; dsimp at le; omega,jh⟩
      have sp : s.card = u.card + 1 := (card_erase_add_one step).symm
      rw [sp,pow_succ,mul_two]
      exact Nat.add_le_add (ih p (by omega) ap) (ih q (by omega) aq)

theorem extend (l : Plan s N) {j : ℕ} (hj : Reach s j) :
    Plan (insert (N,j) s) (N+j) := by
  refine ⟨.add (mem_insert_self _ _) (l.goal.include_steps (subset_insert _ _))
    (hj.include_steps (subset_insert _ _)),?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl | h
  · exact ⟨l.goal.pos,hj.pos,le_rfl⟩
  · have := l.valid _ h
    omega

theorem first : Plan ∅ 1 := ⟨.one,by simp⟩

theorem binary (N : ℕ) (hn : 0 < N) :
    ∃ s : Steps, Plan s N ∧ s.card ≤ 2 * Nat.log 2 N ∧ s.card ≤ N-1 := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      exact ⟨∅,first,by simp⟩
    have ge : 2 ≤ n := by omega
    obtain ⟨s,p,c,d⟩ := ih (n/2) (by omega) (by omega)
    rw [Nat.log_div_base] at c
    have g := Nat.log_pos (by decide : 1 < 2) ge
    have cp := card_insert_le (n/2,n/2) s
    have l := extend p p.goal
    by_cases b : n/2 + n/2 = n
    · rw [b] at l
      exact ⟨_,l,by omega,by omega⟩
    have cq := card_insert_le (n/2+n/2,1) (insert (n/2,n/2) s)
    have r := extend l .one
    rw [show n/2 + n/2 + 1 = n by omega] at r
    exact ⟨_,r,by omega,by omega⟩

theorem sequential_bound {P : Law} {q : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (half : q 0 = 1/2) (fit : P.matchesOn (flat q) (grid h))
    (k : ℕ) (pos : 0 ≤ q (((k:ℝ)+1)*h)) :
    2*((k:ℝ)+1)*(q (k*h) - k*q (((k:ℝ)+1)*h)) ≤ P.tail (2*(k+1)) := by
  obtain ⟨s,p,_,c⟩ := binary (k+1) (Nat.succ_pos _)
  have x := exact_test hh half p fit
  push_cast at x
  rw [add_sub_cancel_right] at x
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.card ≤ k by omega)) pos) _)
    (by positivity)) x

end FlagResolution.Chains
