module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace SmithLayers
open Finset
variable {I : Type*}

/-- Length modulo a power of one prime. k=0 is the trivial observation. -/
def mass (d : ℕ) (e : I → ℕ) (s : Finset I) (k : ℕ) :=
  d*k + ∑ i ∈ s, min k (e i)

theorem increment (d : ℕ) (e : I → ℕ) (s : Finset I) (k : ℕ) :
    mass d e s (k+1) = mass d e s k + (d + (s.filter (fun i => k < e i)).card) := by
  have h : ∀ t : ℕ, min (k+1) t = min k t + if k < t then 1 else 0 := by
    intro t
    split <;> omega
  unfold mass
  simp_rw [h, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  ring

theorem frequency (d : ℕ) (e : I → ℕ) (s : Finset I) (k : ℕ) :
    mass d e s (k+1) + mass d e s (k+1) =
      mass d e s k + mass d e s (k+2) + (s.filter (fun i => e i = k+1)).card := by
  have h : ∀ t : ℕ, min (k+1) t + min (k+1) t =
      min k t + min (k+2) t + if t = k+1 then 1 else 0 := by
    intro t
    split <;> omega
  have ht := sum_congr (s₁ := s) (s₂ := s) rfl (fun i _ => h (e i))
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at ht
  unfold mass
  linarith

theorem tail (d : ℕ) (e : I → ℕ) (s : Finset I) (k : ℕ) (h : ∀ i ∈ s, e i ≤ k) :
    mass d e s (k+1) = mass d e s k + d := by
  rw [increment]
  have h0 : (s.filter (fun i => k < e i)) = ∅ :=
    filter_eq_empty_iff.mpr (fun i hi => not_lt_of_ge (h i hi))
  rw [h0, card_empty, add_zero]

theorem reconstruction {J : Type*} (d r : ℕ) (e : I → ℕ) (f : J → ℕ)
    (s : Finset I) (t : Finset J) (h : ∀ k, mass d e s k = mass r f t k) :
    d = r ∧ ∀ k, (s.filter (fun i => e i = k+1)).card =
      (t.filter (fun i => f i = k+1)).card := by
  constructor
  · let m := s.sup e + t.sup f
    have h₁ := tail d e s m (fun i hi => le_trans (le_sup (f := e) hi) (Nat.le_add_right _ _))
    have h₂ := tail r f t m (fun i hi => le_trans (le_sup (f := f) hi) (Nat.le_add_left _ _))
    rw [h, h] at h₁
    omega
  · intro k
    have h₁ := frequency d e s k
    have h₂ := frequency r f t k
    simp only [h] at h₁
    omega

theorem indistinguishable (k : ℕ) (m : ℕ) (h : m ≤ k) :
    min m (k+1) = min m (k+2) ∧ min (k+2) (k+1) ≠ min (k+2) (k+2) := by omega

end SmithLayers
