module

public import FlagResolution.ShortTest

/-! # Bounds on the integer counts along a backward path -/

@[expose] public section
noncomputable section
namespace FlagResolution.Build
open Finset

def due (u v : ℕ) := max ((u:ℝ) - 2*v) 0

/-- Integer ranks of one path, with exactly one unit of charge. -/
structure Path (n : ℕ) where
  k : ℕ → ℕ
  pos : 0 < k 0
  anti : Antitone k
  cap : k 0 ≤ 2^n
  unit : (∑ j ∈ range n, due (k j) (k (j+1))) + k n = 1

variable {n : ℕ}

def Path.dim (z : Path n) := 2*z.k 0

theorem Path.positive (z : Path n) : 0 < z.dim := Nat.mul_pos (by decide) z.pos

theorem Path.bounded (z : Path n) : z.dim ≤ 2^(n+1) := by
  rw [pow_succ',Path.dim]
  exact Nat.mul_le_mul_left _ z.cap

def first (n : ℕ) : Path n where
  k j := if j = 0 then 1 else 0
  pos := by simp
  anti := by intro i j l; dsimp; split_ifs <;> omega
  cap := by simpa using Nat.one_le_two_pow (n := n)
  unit := by
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ']
      simp [due]

def lift (z : Path n) (a : ℕ) (l : 1 ≤ a) (u : a ≤ 2) : Path (n+1) where
  k
    | 0 => a*z.k 0
    | j+1 => z.k j
  pos := Nat.mul_pos l z.pos
  anti := by
    apply antitone_nat_of_succ_le
    intro j
    cases j with
    | zero => exact Nat.le_mul_of_pos_left _ l
    | succ j => exact z.anti (Nat.le_succ j)
  cap := by rw [pow_succ']; exact Nat.mul_le_mul u z.cap
  unit := by
    rw [sum_range_succ']
    change (∑ j ∈ range n, due (z.k j) (z.k (j+1))) + due (a*z.k 0) (z.k 0) +
      (z.k n:ℝ) = 1
    have b : ((a*z.k 0:ℕ):ℝ) ≤ 2*(z.k 0:ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right (z.k 0) u
    rw [due,max_eq_right (sub_nonpos.mpr b),add_zero]
    exact z.unit

def shift (x : ℕ → ℝ) := fun i => x (i+1)

structure Data (q t : ℕ → ℝ) (n : ℕ) : Prop where
  pos : ∀ i ≤ n, 0 < q i
  nn : ∀ i < n, 0 ≤ t i
  lo : ∀ i < n, q i - 2*q (i+1) ≤ t i
  hi : ∀ i < n, t i ≤ q i - q (i+1)

variable {q t : ℕ → ℝ}

theorem suffix (h : Data q t (n+1)) : Data (shift q) (shift t) n :=
  ⟨fun _ e => h.pos _ (Nat.succ_le_succ e),fun _ e => h.nn _ (Nat.succ_lt_succ e),
   fun _ e => h.lo _ (Nat.succ_lt_succ e),fun _ e => h.hi _ (Nat.succ_lt_succ e)⟩

structure Pack (q t : ℕ → ℝ) (n : ℕ) where
  ι : Type
  [fin : Fintype ι]
  path : ι → Path n
  mass : ι → ℝ
  nn : ∀ i, 0 ≤ mass i
  height : ∀ j ≤ n, (∑ i, mass i * (path i).k j) = q j
  paid : ∀ j < n, (∑ i, mass i * due ((path i).k j) ((path i).k (j+1))) = t j

attribute [instance] Pack.fin

def root (h : Data q t 0) : Pack q t 0 where
  ι := Unit
  path _ := first _
  mass _ := q 0
  nn _ := (h.pos 0 le_rfl).le
  height j e := by simp [show j = 0 by omega,first]
  paid j e := by omega

end FlagResolution.Build
