module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

@[expose] public section

/- Integer ranks, before normalization by d. A 6-entry row lists
   C, A, B, C∩A, C∩B and either A∩B at the center or the adjacent triple.
   The inequalities below are exactly the elementary codimension bounds
   used in Appendix C of the paper. No subspace axioms are formalized here. -/
namespace Tail

structure Row where
  x : ℤ
  a : ℤ
  b : ℤ
  pa : ℤ
  pb : ℤ
  f : ℤ

def Pairs (d : ℤ) (r : Row) : Prop :=
  0 ≤ r.pa ∧ 0 ≤ r.pb ∧ 0 ≤ r.f ∧
  r.x + r.a - d ≤ r.pa ∧ r.x + r.b - d ≤ r.pb

def Central (d : ℤ) (r : Row) : Prop := Pairs d r ∧ r.a + r.b - d ≤ r.f

def Adjacent (d x : ℤ) (r : Row) : Prop :=
  Pairs d r ∧ x + r.a + r.b - 2*d ≤ r.f

def signed (r : Row) : ℤ := r.x + r.a + r.b - r.pa - r.pb - r.f

/-- The center costs one ambient dimension. Each further level costs two. -/
inductive Reads (d : ℤ) : ℕ → ℤ → ℤ → Prop where
  | first (r : Row) (h : Central d r) : Reads d 1 r.x (signed r - d)
  | next {n : ℕ} {x z : ℤ} (r : Row) (h : Reads d n x z) (s : Adjacent d x r) :
      Reads d (n+1) r.x (z + signed r - 2*d)

theorem center (d : ℤ) (r : Row) (h : Central d r) :
    signed r - d ≤ r.x ∧ 2 * (signed r - d) ≤ d := by
  rcases h with ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,h₆⟩
  unfold signed
  constructor <;> omega

theorem step (d x z : ℤ) (r : Row) (s : Adjacent d x r) (hz : z ≤ x) :
    z + signed r - 2*d ≤ r.x ∧ 2 * (z + signed r - 2*d) ≤ z := by
  rcases s with ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,h₆⟩
  unfold signed
  constructor <;> omega

theorem dyadic {d : ℤ} {n : ℕ} {x z : ℤ} (h : Reads d n x z) :
    z ≤ x ∧ (2:ℤ)^n*z ≤ d := by
  induction h with
  | first r h => simpa using center d r h
  | @next n x z r _ s ih =>
    obtain ⟨v,k⟩ := step d x z r s ih.1
    refine ⟨v,?_⟩
    have p : (0:ℤ) ≤ 2^n := pow_nonneg (by decide) _
    rw [pow_succ,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left k p) ih.2

/-- The integer version of the single-draw probability bound. -/
theorem cutoff {d : ℤ} {n : ℕ} {x z : ℤ} (h : Reads d n x z) (small : d < (2:ℤ)^n) :
    z ≤ 0 := by
  by_contra hn
  have h₁ : 1 ≤ z := by omega
  have hp := mul_le_mul_of_nonneg_left h₁ (pow_nonneg (by decide : (0:ℤ) ≤ 2) n)
  rw [mul_one] at hp
  exact (not_le_of_gt small) (le_trans hp (dyadic h).2)

theorem bound {d : ℤ} {n : ℕ} {x z : ℤ} (h : Reads d n x z) :
    (2:ℤ)^n*z ≤ if d ≥ (2:ℤ)^n then d else 0 := by
  split
  · exact (dyadic h).2
  · rename_i small
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by decide) n) (cutoff h (by omega))

end Tail
