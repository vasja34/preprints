module
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace DensityBarriers

/-- Fermat's little theorem via the unit group `(ZMod p)ˣ`. -/
theorem prime_clock (g p : ℕ) (pr : p.Prime) (unit : g.Coprime p) :
    g ^ (p - 1) ≡ 1 [MOD p] := by
  let _ : NeZero p := ⟨pr.ne_zero⟩
  let a : (ZMod p)ˣ := ZMod.unitOfCoprime g unit
  have eq : a ^ (p - 1) = 1 := by
    rw [← Nat.totient_prime pr, ← ZMod.card_units_eq_totient, pow_card_eq_one]
  have e := congrArg (fun t : (ZMod p)ˣ => (t : ZMod p)) eq
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa only [a, Nat.cast_pow, Nat.cast_one, Units.val_pow_eq_pow_val, Units.val_one,
    ZMod.coe_unitOfCoprime] using e

/-- Multiplicative scaling of unit-order congruence. -/
theorem times (g a b r : ℕ) (e : g ^ a ≡ 1 [MOD r]) :
    g ^ (a * b) ≡ 1 [MOD r] := by
  rw [pow_mul]
  simpa using (e.pow b)

/-- Public exponent `C = (N+1)/2 - H` matches the hidden address `J = (p+q)/2 - H` in `(Z/NZ)ˣ`. -/
theorem phase (g x y H J C : ℕ) (p : (2 * x + 1).Prime) (q : (2 * y + 1).Prime)
    (ne : 2 * x + 1 ≠ 2 * y + 1) (gp : g.Coprime (2 * x + 1)) (gq : g.Coprime (2 * y + 1))
    (addr : H + J = x + y + 1) (source : 2 * (C + H) = (2 * x + 1) * (2 * y + 1) + 1) :
    g ^ C ≡ g ^ J [MOD (2 * x + 1) * (2 * y + 1)] := by
  have t : C = J + 2 * x * y := by nlinarith only [addr, source]
  have ep := prime_clock g _ p gp
  have eq := prime_clock g _ q gq
  simp only [Nat.add_sub_cancel] at ep eq
  have both : g ^ (2 * x * y) ≡ 1 [MOD (2 * x + 1) * (2 * y + 1)] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes p q).mpr ne)).mp
    exact ⟨times g _ y _ ep, by rw [show 2 * x * y = 2 * y * x by ring]; exact times g _ x _ eq⟩
  rw [t, pow_add]
  simpa using both.mul_left (g ^ J)

/-- Arithmetic progression factorization of the public power `g^C`. -/
theorem multiple_phase (g n C h r d j : ℕ)
    (e : g ^ C ≡ g ^ (h + r + d * j) [MOD n]) :
    g ^ C ≡ g ^ (h + r) * (g ^ d) ^ j [MOD n] := by
  rw [← pow_mul, ← pow_add]
  exact e

/-- Table-matching congruence `g^c ≡ g^lo * g^r * (g^s)^i [MOD n]`. -/
theorem table_match (g n c j lo i r s : ℕ)
    (phase_eq : g ^ c ≡ g ^ j [MOD n]) (eq : j = lo + r + s * i) :
    g ^ c ≡ g ^ lo * g ^ r * (g ^ s) ^ i [MOD n] := by
  rw [← pow_mul, ← pow_add, ← pow_add, ← eq]
  exact phase_eq

/-- Euclidean decomposition of `j ≥ lo` into residue `r < s` and stride index `i`. -/
theorem meet (j lo s : ℕ) (h : lo ≤ j) (hs : 0 < s) :
    ∃ r i, r < s ∧ j = lo + r + s * i := by
  refine ⟨(j - lo) % s, (j - lo) / s, Nat.mod_lt _ hs, ?_⟩
  have := Nat.mod_add_div (j - lo) s
  omega

/-- Local clock modulus `D = 2^(1 + [N ≡ 3 mod 4]) * 3^[N ≡ 2 mod 3]`. -/
def localClock (n : ℕ) : ℕ :=
  (if n % 4 = 3 then 4 else 2) * (if n % 3 = 2 then 3 else 1)

/-- Always `2 ∣ 2*x*y = (p - 1)*(q - 1)/2`. -/
theorem clock2 (x y : ℕ) : 2 ∣ 2 * x * y := ⟨x * y, by ring⟩

/-- When `N ≡ 3 (mod 4)`, an extra factor of 2 divides `(p - 1)*(q - 1)/2`. -/
theorem clock4 (x y : ℕ) (h : ((2 * x + 1) * (2 * y + 1)) % 4 = 3) : 4 ∣ 2 * x * y := by
  have k : x % 2 = 0 ∨ y % 2 = 0 := by
    rw [show (2 * x + 1) * (2 * y + 1) = 4 * (x * y) + 2 * x + 2 * y + 1 by ring] at h
    omega
  rcases k with a | a
  · exact ⟨(x / 2) * y, by
      nlinarith only [congrArg (fun v : ℕ => 2 * v * y) (show x = 2 * (x / 2) by omega)]⟩
  · exact ⟨x * (y / 2), by
      nlinarith only [congrArg (fun v : ℕ => 2 * x * v) (show y = 2 * (y / 2) by omega)]⟩

/-- When `N ≡ 2 (mod 3)`, a factor of 3 divides `(p - 1)*(q - 1)/2`. -/
theorem clock3 (x y : ℕ) (h : ((2 * x + 1) * (2 * y + 1)) % 3 = 2) : 3 ∣ 2 * x * y := by
  have f : ((2 * (x % 3) + 1) * (2 * (y % 3) + 1)) % 3 = 2 := by
    simpa [Nat.add_mod, Nat.mul_mod] using h
  have m : ∀ a b : Fin 3, (2 * a.val + 1) * (2 * b.val + 1) % 3 = 2 → a.val = 0 ∨ b.val = 0 := by
    decide
  rcases m ⟨_, Nat.mod_lt x (by decide : 0 < 3)⟩ ⟨_, Nat.mod_lt y (by decide : 0 < 3)⟩ f with hx | hy
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hx) _) _
  · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hy) _

/-- Combined local clock divisibility: `localClock ((2*x+1)*(2*y+1)) ∣ 2*x*y`. -/
theorem local_clock_divides (x y : ℕ) : localClock ((2 * x + 1) * (2 * y + 1)) ∣ 2 * x * y := by
  by_cases h4 : ((2 * x + 1) * (2 * y + 1)) % 4 = 3 <;>
  by_cases h3 : ((2 * x + 1) * (2 * y + 1)) % 3 = 2 <;>
  simp only [localClock, h4, h3, ↓reduceIte, mul_one]
  · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 3) (clock4 x y h4) (clock3 x y h3)
  · exact clock4 x y h4
  · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) (clock2 x y) (clock3 x y h3)
  · exact clock2 x y

/-- Local maximality witnesses: in `((Z/mZ)ˣ)^2`, no larger power of 2 or 3 divides `(x-1)*(y-1)/2` universally. -/
theorem clock_local_maximality :
    (3 * 3 % 4 = 1 ∧ ¬ 4 ∣ ((3 - 1) * (3 - 1) / 2)) ∧
    (5 * 7 % 4 = 3 ∧ 4 ∣ ((5 - 1) * (7 - 1) / 2) ∧ ¬ 8 ∣ ((5 - 1) * (7 - 1) / 2)) ∧
    (5 * 5 % 3 = 1 ∧ ¬ 3 ∣ ((5 - 1) * (5 - 1) / 2)) ∧
    (5 * 13 % 3 = 2 ∧ 3 ∣ ((5 - 1) * (13 - 1) / 2) ∧ ¬ 9 ∣ ((5 - 1) * (13 - 1) / 2)) := by decide

end DensityBarriers
