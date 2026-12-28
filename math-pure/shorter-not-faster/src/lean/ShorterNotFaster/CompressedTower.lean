module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Compressed Frobenius codes, inverse-limit observation towers, and 3D Walsh Parseval

Formalizes:
* Compressed Frobenius power and sum laws in `ℤ / (p * q)ℤ` (`compressed_power`, `compressed_sum`)
* Universal property of the inverse-limit observation tower `Thread A` (`thread_ext`, `tower_universal`, `tower_equivalent`)
* Non-unit divisibility mask identities (`unit_loss`, `mask_spectrum`, `sum_address`, `two_roots`, `control_gap`)
* Exact 8-point 3D Walsh–Hadamard involution and Parseval energy conservation (`walsh3d_involution`, `walsh3d_parseval`)
-/

@[expose] public section

namespace ShorterNotFaster

section CompressedFrobenius

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem local_code (x : ZMod p) (m : ℕ) : x ^ (p * m + 1) = x ^ (p + m) := by
  rw [pow_add, pow_one, pow_mul, ZMod.pow_card, pow_add, ZMod.pow_card, mul_comm]

theorem compressed_power (cop : p.Coprime q) (x : ZMod (p * q)) :
    x ^ (p * q + 1) = x ^ (p + q) := by
  apply (ZMod.chineseRemainder cop).injective
  rw [map_pow, map_pow]
  generalize (ZMod.chineseRemainder cop) x = y
  apply Prod.ext
  · change y.1 ^ (p * q + 1) = y.1 ^ (p + q)
    exact local_code y.1 q
  · change y.2 ^ (p * q + 1) = y.2 ^ (p + q)
    rw [Nat.mul_comm p q, Nat.add_comm p q]
    exact local_code y.2 p

theorem local_sum (x : ZMod p) (m : ℕ) : x ^ (p * m) + x = x ^ p + x ^ m := by
  rw [pow_mul, ZMod.pow_card, add_comm]

theorem compressed_sum (cop : p.Coprime q) (x : ZMod (p * q)) :
    x ^ (p * q) + x = x ^ p + x ^ q := by
  apply (ZMod.chineseRemainder cop).injective
  simp only [map_add, map_pow]
  generalize (ZMod.chineseRemainder cop) x = y
  apply Prod.ext
  · change y.1 ^ (p * q) + y.1 = y.1 ^ p + y.1 ^ q
    exact local_sum y.1 q
  · change y.2 ^ (p * q) + y.2 = y.2 ^ p + y.2 ^ q
    rw [Nat.mul_comm p q, add_comm (y.2 ^ p)]
    exact local_sum y.2 p

end CompressedFrobenius

theorem cubic_diff {K : Type} [CommRing K] (x y c : K) :
    (x ^ 3 + c * x) - (y ^ 3 + c * y) = (x - y) * (x ^ 2 + x * y + y ^ 2 + c) := by
  ring

theorem energy_identity (a b x y : ℤ) :
    4 * (x * y) + a * b - (2 * x - a) * (2 * y - b) = 2 * (b * x + a * y) := by
  ring

theorem solve_gap (a b x y : ℤ) :
    (b * x + a * y) ^ 2 - 4 * b * a * (x * y) = (b * x - a * y) ^ 2 := by
  ring

theorem square_diff (x y : ℤ) :
    (x + y) ^ 2 - 4 * (x * y) = (y - x) ^ 2 := by
  ring

theorem window_bound (A B i j w t : ℤ) (hB : 0 < B) (hi : 0 ≤ i)
    (hA : i < A) (ht : 0 ≤ t) (hw : t ≤ w)
    (heq : t = B * i + A * j - A * B) : 0 < j ∧ A * j ≤ w + A * B := by
  constructor
  · by_contra! h
    have ha : 0 ≤ A := le_trans hi (le_of_lt hA)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha h, mul_lt_mul_of_pos_left hA hB]
  · nlinarith [mul_nonneg (le_of_lt hB) hi]

/-- A projective observation tower with forgetful maps `Slice (n + 1) → Slice n`. -/
structure Tower where
  Slice : ℕ → Type
  forget : (n : ℕ) → Slice (n + 1) → Slice n

/-- A coherent thread (element of the inverse limit) of an observation tower `A`. -/
structure Thread (A : Tower) where
  obs : (n : ℕ) → A.Slice n
  law : ∀ n, A.forget n (obs (n + 1)) = obs n

theorem thread_ext {A : Tower} (x y : Thread A) (h : ∀ n, x.obs n = y.obs n) : x = y := by
  cases x
  cases y
  simp only at h
  congr
  exact funext h

/-- Universal property: every coherent cone into `A` factors uniquely through `Thread A`. -/
theorem tower_universal {A : Tower} {X : Type} (u : (n : ℕ) → X → A.Slice n)
    (ok : ∀ n x, A.forget n (u (n + 1) x) = u n x) :
    ∃! f : X → Thread A, ∀ n x, (f x).obs n = u n x :=
  ⟨fun x => ⟨fun n => u n x, fun n => ok n x⟩, fun _ _ => rfl,
    fun _ h => funext fun x => thread_ext _ _ fun n => h n x⟩

theorem tower_equivalent {A : Tower} {X Y : Type} (u : X → Thread A) (v : Y → Thread A)
    (_hu : Function.Bijective u) (hv : Function.Bijective v) :
    ∃! f : X → Y, v ∘ f = u := by
  choose g hg using hv.surjective
  refine ⟨fun x => g (u x), funext (fun x => hg _), ?_⟩
  intro f e
  exact funext fun x => hv.injective ((congrFun e x).trans (hg (u x)).symm)

theorem mask_spectrum (p q j n h v t : ℤ) (a : n = p * q) (b : p + q = 2 * t)
    (c : t = h + j) (d : q - p = 2 * v) : (h + j) ^ 2 - n = v ^ 2 := by
  have l : p = h + j - v := by omega
  have r : q = h + j + v := by omega
  rw [a, l, r]
  ring

theorem unit_loss (p q n : ℤ) (a : p * q = n) : n - 1 - (p - 1) * (q - 1) = p + q - 2 := by
  rw [← a]
  ring

theorem sum_address (p q j h s : ℤ) (a : p + q = 2 * (h + j)) (b : s = p + q - 2) :
    s + 2 - 2 * h = 2 * j := by
  omega

theorem two_roots (p q x : ℤ) : x * x - (p + q) * x + p * q = (x - p) * (x - q) := by
  ring

theorem control_gap (n c t h : ℤ) (x : 2 * c = n + 1 - 2 * h) (y : 2 * t = n - 1) :
    t - c = h - 1 := by
  omega

theorem haar_step (a b : ℤ) :
    ((a + b) + (a - b) = 2 * a) ∧ ((a + b) - (a - b) = 2 * b) ∧
    (a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) :=
  ⟨by ring, by ring, by ring⟩

theorem clock_repeat (a b n k : ℤ) (h : a - b = k * n) (m : ℤ) :
    m * a - m * b = (m * k) * n := by
  rw [← mul_sub, h]
  ring

theorem nearest_multiple (a b q r : ℤ) (h : a = b * q + r) (h1 : 0 ≤ r) (h2 : r < b) :
    b * q ≤ a ∧ a < b * (q + 1) := by
  rw [h, mul_add, mul_one]
  omega

/-- Exact 8-point 3D Walsh–Hadamard transform `H_2 ⊗ H_2 ⊗ H_2` on `Fin 8 → ℤ`. -/
def walsh3d (x : Fin 8 → ℤ) : Fin 8 → ℤ
  | 0 => x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7
  | 1 => x 0 - x 1 + x 2 - x 3 + x 4 - x 5 + x 6 - x 7
  | 2 => x 0 + x 1 - x 2 - x 3 + x 4 + x 5 - x 6 - x 7
  | 3 => x 0 - x 1 - x 2 + x 3 + x 4 - x 5 - x 6 + x 7
  | 4 => x 0 + x 1 + x 2 + x 3 - x 4 - x 5 - x 6 - x 7
  | 5 => x 0 - x 1 + x 2 - x 3 - x 4 + x 5 - x 6 + x 7
  | 6 => x 0 + x 1 - x 2 - x 3 - x 4 - x 5 + x 6 + x 7
  | 7 => x 0 - x 1 - x 2 + x 3 - x 4 + x 5 + x 6 - x 7

theorem walsh3d_involution (x : Fin 8 → ℤ) (i : Fin 8) :
    walsh3d (walsh3d x) i = 8 * x i := by
  fin_cases i <;> simp [walsh3d] <;> ring

theorem walsh3d_parseval_total (x : Fin 8 → ℤ) :
    ∑ r : Fin 8, (walsh3d x r) ^ 2 = 8 * ∑ i : Fin 8, (x i) ^ 2 := by
  simp [Fin.sum_univ_eight, walsh3d]
  ring

theorem walsh3d_parseval (x : Fin 8 → ℤ) :
    8 * ∑ i : Fin 8, (x i) ^ 2 =
      (walsh3d x 0) ^ 2 + ∑ r : Fin 7, (walsh3d x r.succ) ^ 2 := by
  rw [← walsh3d_parseval_total x, Fin.sum_univ_succ]

end ShorterNotFaster
