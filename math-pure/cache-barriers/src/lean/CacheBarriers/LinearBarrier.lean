module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear Cache Barriers, Monotone GCD Thresholds, and Tilted `N^2` Lifts

Formalizes Theorem 1(a):
- Monotone GCD prefix `gcdPrefix n k = gcd_{0 ≤ i ≤ k} (n, C(n, i))`, proving
  `gcdPrefix n k ≠ n ↔ n.minFac ≤ k` without boundary rebounds, and a complete
  window-based factorization algorithm `solve`.
- Exact collapse of tilted `N^2` binomial projections `folded`.
- Sharp linear rank lower bound `k + 1 ≤ r_cache` over every field `K` for
  any offline separable linear cache computing `unitFlag n (x + y) k` on
  `[n.minFac - 2*k - 1, n.minFac - k - 1] × [0, k]` whenever `2*k < n.minFac`.
-/

namespace CacheBarriers

/-- Binomial identity `C(n, i) * i = n * C(n - 1, i - 1)` for `0 < n` and `0 < i`. -/
theorem choose_mul_eq (n i : ℕ) (hn : 0 < n) (hi : 0 < i) :
    n.choose i * i = n * (n - 1).choose (i - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    cases i with
    | zero => omega
    | succ j =>
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (m + 1) (j + 1)
      have h2 := Nat.descFactorial_eq_factorial_mul_choose m j
      have hstep : (m + 1).descFactorial (j + 1) = (m + 1) * m.descFactorial j :=
        Nat.succ_descFactorial_succ m j
      rw [h1, Nat.factorial_succ, h2] at hstep
      have hmul : j.factorial * ((m + 1).choose (j + 1) * (j + 1)) =
          j.factorial * ((m + 1) * m.choose j) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j) hmul

/-- For prime `p ∣ n`, `C(n, p) ≡ n / p [MOD n]`. -/
theorem row_jump (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n.choose p ≡ n / p [MOD n] := by
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  have hdiv : p * m / p = m := Nat.mul_div_cancel_left m hp.pos
  rw [hdiv]
  have hid : (p * m).choose p * p = p * m * (p * m - 1).choose (p - 1) :=
    choose_mul_eq (p * m) p hn hp.pos
  have hstep : (p * m).choose p = m * (p * m - 1).choose (p - 1) := by
    have hmul : p * (p * m).choose p = p * (m * (p * m - 1).choose (p - 1)) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  have hmodp : (p * m - 1).choose (p - 1) ≡ 1 [MOD p] := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    have hfac_ne : (((p - 1).factorial : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hdvd_le : ∀ k : ℕ, p ∣ k.factorial → p ≤ k := by
        intro k
        induction k with
        | zero =>
          intro h; have := Nat.le_of_dvd (by decide : 0 < 1) h; have := hp.two_le; omega
        | succ k ih =>
          rw [Nat.factorial_succ]
          intro h
          rcases hp.dvd_mul.mp h with h1 | h2
          · exact Nat.le_of_dvd (Nat.succ_pos k) h1
          · exact (ih h2).trans (Nat.le_succ k)
      have hle : p ≤ p - 1 := hdvd_le (p - 1) hdvd
      have h2 := hp.two_le
      omega
    apply mul_right_cancel₀ hfac_ne
    rw [Nat.cast_one, one_mul, ← Nat.cast_mul, Nat.mul_comm,
      ← Nat.descFactorial_eq_factorial_mul_choose]
    have haux : ∀ k ≤ p - 1,
        (((p * m - 1).descFactorial k : ℕ) : ZMod p) =
        (((p - 1).descFactorial k : ℕ) : ZMod p) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
          ih (by omega)]
        congr 1
        have ha : p * m - 1 - k + (k + 1) = p * m := by
          have : p ≤ p * m := Nat.le_mul_of_pos_right p hm
          omega
        have hb : p - 1 - k + (k + 1) = p := by omega
        have h1 : (((p * m - 1 - k : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p)) = 0 := by
          rw [← Nat.cast_add, ha, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        have h2 : (((p - 1 - k : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p)) = 0 := by
          rw [← Nat.cast_add, hb, ZMod.natCast_self]
        linear_combination h1 - h2
    rw [haux (p - 1) le_rfl, Nat.descFactorial_self]
  rw [hstep]
  have hmul : m * (p * m - 1).choose (p - 1) ≡ m * 1 [MOD m * p] := hmodp.mul_left' m
  rw [Nat.mul_one, Nat.mul_comm m p] at hmul
  exact hmul

/-- Monotone GCD of the binomial row prefix `C(n, 1), ..., C(n, k)` seeded with `n`. -/
def gcdPrefix (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => (gcdPrefix n k).gcd (n.choose (k + 1))

theorem content_dvd (n k : ℕ) : gcdPrefix n k ∣ n := by
  induction k with
  | zero => exact dvd_refl _
  | succ k ih => exact (Nat.gcd_dvd_left _ _).trans ih

theorem content_before (n k : ℕ) (h : k < n.minFac) : gcdPrefix n k = n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gcdPrefix, ih (by omega)]
    apply Nat.gcd_eq_left
    have u := Nat.coprime_of_lt_minFac (by omega : k + 1 ≠ 0) h
    apply u.dvd_of_dvd_mul_left
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.mul_comm, choose_mul_eq (m + 1) (k + 1) (by omega) (by omega)]
      exact Nat.dvd_mul_right ..

theorem prime_drop (n : ℕ) (hn : 2 ≤ n) :
    n.choose n.minFac ≡ n / n.minFac [MOD n] :=
  row_jump n _ (by omega) (Nat.minFac_prime (by omega)) n.minFac_dvd

/-- Exact monotone threshold without boundary rebounds: `gcdPrefix n k ≠ n ↔ n.minFac ≤ k`. -/
theorem content_bit (n k : ℕ) (hn : 2 ≤ n) :
    gcdPrefix n k ≠ n ↔ n.minFac ≤ k := by
  constructor
  · intro h; by_contra he; exact h (content_before _ _ (by omega))
  · intro h
    suffices aux : ¬ n ∣ gcdPrefix n k by
      intro e; apply aux; rw [e]
    induction k, h using Nat.le_induction with
    | base =>
      intro g
      have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
      have hit : n ∣ n.choose n.minFac := by
        have a : n.minFac = n.minFac - 1 + 1 := by omega
        conv at g => rhs; arg 2; rw [a]
        rw [gcdPrefix, ← a] at g
        exact g.trans (Nat.gcd_dvd_right ..)
      have u := (prime_drop n hn).symm.trans (Nat.modEq_zero_iff_dvd.mpr hit)
      exact (not_le.mpr (Nat.div_lt_self (show 0 < n by omega) (show 1 < n.minFac by omega)))
        (Nat.le_of_dvd (Nat.div_pos (Nat.minFac_le (by omega)) (by omega))
          (Nat.modEq_zero_iff_dvd.mp u))
    | succ k h ih => exact fun d => ih (d.trans (Nat.gcd_dvd_left ..))

/-- At `k = ⌊√n⌋`, the monotone GCD threshold characterizes compositeness. -/
theorem at_root (n : ℕ) (hn : 2 ≤ n) :
    gcdPrefix n n.sqrt ≠ n ↔ ¬ n.Prime := by
  rw [content_bit n _ hn]
  constructor
  · intro h hp
    exact (Nat.prime_def_le_sqrt.mp hp).2 _ (Nat.minFac_prime (by omega)).two_le h n.minFac_dvd
  · intro np
    exact Nat.le_sqrt.mpr (by simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) np)

/-- Shifted factorial block `W x k = (x + 1)(x + 2)...(x + k)`. -/
def windowProd (x k : ℕ) : ℕ := (List.range' (x + 1) k).prod

theorem window_double (x k : ℕ) :
    windowProd x (2 * k) = windowProd x k * windowProd (x + k) k := by
  unfold windowProd
  rw [two_mul, ← List.range'_append, List.prod_append, one_mul]
  rw [show x + 1 + k = x + k + 1 by omega]

theorem window_safe (n x k : ℕ) (hl : x + k < n.minFac) :
    Nat.Coprime n (windowProd x k) := by
  induction k generalizing x with
  | zero => simp [windowProd]
  | succ k h =>
    unfold windowProd
    rw [List.range'_succ, List.prod_cons, Nat.coprime_mul_iff_right]
    exact ⟨Nat.coprime_of_lt_minFac (by omega) (by omega), h (x + 1) (by omega)⟩

theorem window_hit (n x k : ℕ) (h : x < n.minFac) (e : n.minFac ≤ x + k) :
    n.minFac ∣ windowProd x k := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    unfold windowProd
    rw [List.range'_succ, List.prod_cons]
    by_cases b : n.minFac = x + 1
    · rw [b]; exact Nat.dvd_mul_right ..
    · exact dvd_mul_of_dvd_right (ih (x + 1) (by omega) (by omega)) _

theorem window_iff (n x k : ℕ) (hn : 2 ≤ n) (h : x < n.minFac) :
    ¬ n.Coprime (windowProd x k) ↔ n.minFac ≤ x + k := by
  constructor
  · intro u; by_contra he; exact u (window_safe _ _ _ (by omega))
  · intro e u
    have v : n.minFac ∣ n.gcd (windowProd x k) := Nat.dvd_gcd n.minFac_dvd (window_hit n x k h e)
    rw [show n.gcd (windowProd x k) = 1 from u] at v
    have := Nat.le_of_dvd (by decide : 0 < 1) v
    have := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    omega

/-- Left-to-right block scan extracting the smallest prime divisor up to `√n`. -/
def scan (n d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | f + 1, x =>
    if n.sqrt ≤ x then n else
    let w := min d (n.sqrt - x)
    if n.gcd (windowProd x w) = 1 then scan n d f (x + w)
    else walk n w x
where walk (n : ℕ) : ℕ → ℕ → ℕ
    | 0, x => x + 1
    | k + 1, x => if (x + 1) ∣ n then x + 1 else walk n k (x + 1)

theorem walk_ok (n w x : ℕ) (hx : 1 ≤ x) (hp : x < n.minFac)
    (he : n.minFac ≤ x + w) : scan.walk n w x = n.minFac := by
  induction w generalizing x with
  | zero => omega
  | succ w ih =>
    rw [scan.walk]
    split
    · rename_i hd; have := Nat.minFac_le_of_dvd (by omega) hd; omega
    · rename_i hd
      have ne : x + 1 ≠ n.minFac := by
        intro e; rw [e] at hd; exact hd n.minFac_dvd
      exact ih (x + 1) (by omega) (by omega) (by omega)

theorem end_prime (n : ℕ) (hn : 2 ≤ n) (h : n.sqrt < n.minFac) :
    n = n.minFac := by
  by_cases pp : n.Prime
  · exact pp.minFac_eq.symm
  have := Nat.le_sqrt.mpr (by simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) pp)
  omega

theorem scan_ok (n d f x : ℕ) (hn : 2 ≤ n) (hx : 1 ≤ x) (hp : x < n.minFac)
    (enough : n.sqrt ≤ x + f * d) : scan n d f x = n.minFac := by
  induction f generalizing x with
  | zero =>
    rw [scan]
    rw [zero_mul] at enough
    exact end_prime n hn (by omega)
  | succ f ih =>
    rw [scan]
    split
    · exact end_prime n hn (by omega)
    · dsimp only
      rw [Nat.succ_mul] at enough
      split
      · rename_i yes
        have g := window_iff n x (min d (n.sqrt - x)) hn hp
        have lt : x + min d (n.sqrt - x) < n.minFac :=
          lt_of_not_ge (fun e => g.mpr e yes)
        exact ih _ (by omega) lt (by omega)
      · rename_i ne
        exact walk_ok n _ x hx hp ((window_iff _ _ _ hn hp).mp ne)

def blockWidth (n : ℕ) : ℕ := n.sqrt.sqrt + 1
def firstFactor (n : ℕ) : ℕ := scan n (blockWidth n) (blockWidth n) 1

theorem first_ok (n : ℕ) (hn : 2 ≤ n) : firstFactor n = n.minFac :=
  scan_ok n _ _ 1 hn le_rfl (Nat.minFac_prime (by omega)).one_lt
    (by have a : n.sqrt < blockWidth n * blockWidth n := Nat.lt_succ_sqrt n.sqrt; omega)

theorem size_mul_ge (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a.size + b.size - 1 ≤ (a * b).size := by
  have h1 : 2 ^ (a.size - 1) ≤ a := by
    have := Nat.lt_size.mp (show a.size - 1 < a.size by
      have := Nat.size_pos.mpr ha; omega)
    exact this
  have h2 : 2 ^ (b.size - 1) ≤ b := by
    have := Nat.lt_size.mp (show b.size - 1 < b.size by
      have := Nat.size_pos.mpr hb; omega)
    exact this
  have hprod : 2 ^ (a.size + b.size - 2) ≤ a * b := by
    have heq : a.size - 1 + (b.size - 1) = a.size + b.size - 2 := by
      have := Nat.size_pos.mpr ha; have := Nat.size_pos.mpr hb; omega
    rw [← heq, pow_add]
    exact Nat.mul_le_mul h1 h2
  have hlt : a.size + b.size - 2 < (a * b).size := Nat.lt_size.mpr hprod
  omega

def peel : ℕ → ℕ → List ℕ
  | 0, _ => []
  | t + 1, n => if n < 2 then [] else firstFactor n :: peel t (n / firstFactor n)

def solve (n : ℕ) : List ℕ := peel n.size n

theorem peel_ok (t n : ℕ) (hn : 0 < n) (ht : n.size ≤ t) :
    (peel t n).prod = n ∧ ∀ p ∈ peel t n, Nat.Prime p := by
  induction t generalizing n with
  | zero => have := Nat.size_pos.mpr hn; omega
  | succ t ih =>
    by_cases h : n < 2
    · have : n = 1 := by omega
      subst n; simp [peel]
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have prod := Nat.mul_div_cancel' n.minFac_dvd
    have hq : 0 < n / n.minFac := Nat.div_pos (Nat.minFac_le hn) hp.pos
    have b := size_mul_ge n.minFac (n / n.minFac) hp.pos hq
    rw [prod] at b
    have : 1 < n.minFac.size := Nat.lt_size.mpr hp.two_le
    obtain ⟨pe, pr⟩ := ih _ hq (by omega)
    have hpeel : peel (t + 1) n = n.minFac :: peel t (n / n.minFac) := by
      simp [peel, h, first_ok n (by omega)]
    rw [hpeel]
    refine ⟨by rw [List.prod_cons, pe, prod], fun p mem => ?_⟩
    rcases List.mem_cons.mp mem with e | rest
    · exact e.symm ▸ hp
    exact pr _ rest

theorem complete_all (n : ℕ) (hn : 0 < n) :
    (solve n).prod = n ∧ ∀ p ∈ solve n, Nat.Prime p :=
  peel_ok _ n hn le_rfl

/-! ### Second-order `N^2` lift collapse -/

theorem linear_lift (n u k : ℕ) :
    (1 + n * u) ^ k ≡ 1 + n * (u * k) [MOD n ^ 2] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [pow_succ]
    refine (ih.mul_right _).trans ?_
    rw [show (1 + n * (u * k)) * (1 + n * u) = 1 + n * (u * (k + 1)) + n ^ 2 * (u ^ 2 * k) by ring]
    have h0 := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right (n ^ 2) (u ^ 2 * k))).add_left
      (1 + n * (u * (k + 1)))
    rw [Nat.add_zero] at h0
    exact h0

theorem scaled_choose (n u i : ℕ) (hn : 0 < n) :
    n.choose i * (1 + n * u) ^ i ≡ n.choose i [MOD n ^ 2] := by
  apply ((linear_lift n u i).mul_left _).trans
  have d : n ∣ n.choose i * i := by
    by_cases e : i = 0
    · simp [e]
    rw [choose_mul_eq _ _ hn (by omega)]; exact Nat.dvd_mul_right ..
  obtain ⟨r, hr⟩ := d
  rw [show n.choose i * (1 + n * (u * i)) = n.choose i + (n.choose i * i) * (n * u) by ring,
      hr, show n * r * (n * u) = n ^ 2 * (r * u) by ring]
  have h0 := (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right (n ^ 2) (r * u))).add_left
    (n.choose i)
  rw [Nat.add_zero] at h0
  exact h0

/-- Tilted cyclic projection `∑_{0 ≤ i < l} C(n, j + m*i) * a^i`. -/
def folded (n m j a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => folded n m j a l + n.choose (j + m * l) * a ^ l

theorem twist_proj (n m j t u l : ℕ) (hn : 0 < n) (e : t ≡ u * m [MOD n]) :
    folded n m j (1 + n * t) l * (1 + n * u) ^ j ≡ folded n m j 1 l [MOD n ^ 2] := by
  have r : 1 + n * t ≡ (1 + n * u) ^ m [MOD n ^ 2] := by
    have z := (e.mul_left' n).add_left 1
    rw [← pow_two] at z
    exact z.trans (linear_lift n u m).symm
  induction l with
  | zero => simp [folded, Nat.ModEq]
  | succ l ih =>
    simp only [folded]; rw [Nat.add_mul]
    apply ih.add
    apply (((r.pow l).mul_left _).mul_right _).trans
    rw [one_pow, mul_one, Nat.mul_assoc, ← pow_mul, ← pow_add, Nat.add_comm (m * l)]
    exact scaled_choose _ _ _ hn

theorem lift_free (n m j t u : ℕ) (hn : 0 < n) (e : t ≡ u * m [MOD n]) :
    folded n m j (1 + n * t) (n + 1) * (1 + n * (u * j)) ≡
      folded n m j 1 (n + 1) [MOD n ^ 2] :=
  ((linear_lift n u j).symm.mul_left _).trans (twist_proj n m j t u _ hn e)

/-- Exact recovery of every tilted `N^2` coordinate from the untilted `N^2` projection. -/
theorem twist_read (n m j t u l : ℕ) (hn : 0 < n) (e : t ≡ u * m [MOD n]) :
    folded n m j (1 + n * t) l ≡
      folded n m j 1 l * (1 + n * (n - u % n) * j) [MOD n ^ 2] := by
  let a := 1 + n * (u * j)
  let b := 1 + n * (n - u % n) * j
  have le := (Nat.mod_lt u hn).le
  have h : u + (n - u % n) = n * (u / n + 1) := by
    have h := Nat.mod_add_div u n
    rw [Nat.mul_add, Nat.mul_one]; omega
  have inv : a * b ≡ 1 [MOD n ^ 2] := by
    unfold a b
    rw [show (1 + n * (u * j)) * (1 + n * (n - u % n) * j) =
      1 + n * (u + (n - u % n)) * j + n ^ 2 * (u * (n - u % n) * j ^ 2) by ring, h,
      show 1 + n * (n * (u / n + 1)) * j + n ^ 2 * (u * (n - u % n) * j ^ 2) =
      1 + n ^ 2 * ((u / n + 1) * j + u * (n - u % n) * j ^ 2) by ring]
    have h0 := (Nat.modEq_zero_iff_dvd.mpr
      (Nat.dvd_mul_right (n ^ 2) ((u / n + 1) * j + u * (n - u % n) * j ^ 2))).add_left 1
    rw [Nat.add_zero] at h0
    exact h0
  have z := (((linear_lift n u j).symm.mul_left _).trans (twist_proj n m j t u l hn e)).mul_right b
  rw [Nat.mul_assoc] at z
  simpa [b] using (inv.symm.mul_left (folded n m j (1 + n * t) l)).trans z

/-! ### Offline separable linear cache rank barrier over every field -/

/-- Coprimality indicator `U_n(x, k) = 1[gcd(n, W(x, k)) = 1]`. -/
def unitFlag (n x k : ℕ) : ℕ := if n.gcd (windowProd x k) = 1 then 1 else 0

def shiftOrigin (n k : ℕ) : ℕ := n.minFac - 2 * k - 1
def shiftCoord (n k i j : ℕ) : ℕ := shiftOrigin n k + i + (k - j)
def shiftEntry (n k i j : ℕ) : ℕ := unitFlag n (shiftCoord n k i j) k

theorem shift_diagonal (n k j : ℕ) (side : 2 * k < n.minFac) (hj : j ≤ k) :
    shiftEntry n k j j = 1 := by
  have h : shiftCoord n k j j + k < n.minFac := by unfold shiftCoord shiftOrigin; omega
  have hg : n.gcd (windowProd (shiftCoord n k j j) k) = 1 := window_safe _ _ _ h
  simp [shiftEntry, unitFlag, hg]

theorem shift_below_tri (n k i j : ℕ) (hn : 2 ≤ n) (side : 2 * k < n.minFac)
    (hi : i ≤ k) (hj : j < i) : shiftEntry n k i j = 0 := by
  have h : shiftCoord n k i j < n.minFac := by unfold shiftCoord shiftOrigin; omega
  have e : n.minFac ≤ shiftCoord n k i j + k := by unfold shiftCoord shiftOrigin; omega
  have hne : n.gcd (windowProd (shiftCoord n k i j) k) ≠ 1 := (window_iff _ _ _ hn h).mpr e
  simp [shiftEntry, unitFlag, hne]

/-- Ring-valued linear combination of rows of the `(k + 1) × (k + 1)` shift matrix. -/
def blend (R : Type*) [CommRing R] (n k : ℕ) (c : ℕ → R) (j : ℕ) : ℕ → R
  | 0 => 0
  | l + 1 => blend R n k c j l + c l * (shiftEntry n k l j : R)

theorem isolate_ring (R : Type*) [CommRing R] (n k j : ℕ) (hn : 2 ≤ n)
    (side : 2 * k < n.minFac) (hj : j ≤ k) (c : ℕ → R) (prev : ∀ i < j, c i = 0) :
    blend R n k c j (k + 1) = c j := by
  have vanish : ∀ l ≤ j, blend R n k c j l = 0 := by
    intro l
    induction l with
    | zero => intros; rfl
    | succ l ih =>
      intro h
      rw [blend, ih (by omega), prev l (by omega), zero_mul, add_zero]
  have keep : ∀ l, j ≤ l → l ≤ k → blend R n k c j (l + 1) = c j := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base =>
      intro h
      rw [blend, vanish _ le_rfl, shift_diagonal _ _ _ side hj, Nat.cast_one, mul_one, zero_add]
    | succ l hl ih =>
      intro h
      rw [blend, ih (by omega), shift_below_tri n k (l + 1) j hn side h (by omega),
        Nat.cast_zero, mul_zero, add_zero]
  exact keep k hj le_rfl

/-- Row linear independence over every commutative ring `R`. -/
theorem independent_ring (R : Type*) [CommRing R] (n k : ℕ) (hn : 2 ≤ n)
    (side : 2 * k < n.minFac) (c : ℕ → R) (h : ∀ j ≤ k, blend R n k c j (k + 1) = 0) :
    ∀ j ≤ k, c j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    exact (isolate_ring R _ _ _ hn side hj c (fun i hi => ih i hi (by omega))).symm.trans (h j hj)

theorem blend_eq_fin_sum (R : Type*) [CommRing R] (n k : ℕ) (c : ℕ → R) (j : ℕ) :
    ∀ L, blend R n k c j L = ∑ i : Fin L, c i.val * (shiftEntry n k i.val j : R) := by
  intro L
  induction L with
  | zero => simp [blend]
  | succ L ih =>
    rw [blend, ih, Fin.sum_univ_castSucc]
    rfl

/-- Any offline separable linear cache `U(x + y) = ∑_{u < r} f_u(x) g_u(y)` over any field `K`
    covering `[p_* - 2k - 1, p_* - k - 1] × [0, k]` requires rank `r ≥ k + 1`. -/
theorem rank_lower_bound_field {K : Type*} [Field K] (n k r_cache : ℕ)
    (hn : 2 ≤ n) (side : 2 * k < n.minFac)
    (f g : Fin r_cache → ℕ → K)
    (rep : ∀ x, shiftOrigin n k ≤ x → x ≤ n.minFac - k - 1 → ∀ y ≤ k,
      (unitFlag n (x + y) k : K) = ∑ u : Fin r_cache, f u x * g u y) :
    k + 1 ≤ r_cache := by
  classical
  let row : Fin (k + 1) → (Fin (k + 1) → K) := fun i j => (shiftEntry n k i.val j.val : K)
  let basis : Fin r_cache → (Fin (k + 1) → K) := fun u j => g u (k - j.val)
  let W : Submodule K (Fin (k + 1) → K) := Submodule.span K (Set.range basis)
  have hli : LinearIndependent K row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let cNat : ℕ → K := fun m => if hm : m < k + 1 then c ⟨m, hm⟩ else 0
    have hzero : ∀ j ≤ k, blend K n k cNat j (k + 1) = 0 := by
      intro j hj
      rw [blend_eq_fin_sum]
      have hfun := congr_fun hc ⟨j, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hfun
      refine (Finset.sum_congr rfl fun x _ => ?_).trans hfun
      simp only [cNat, x.isLt, ↓reduceDIte, row]
    have hi := independent_ring K n k hn side cNat hzero i.val (by omega)
    simp only [cNat, i.isLt, ↓reduceDIte] at hi
    exact hi
  have hmem : ∀ i : Fin (k + 1), row i ∈ W := by
    intro i
    have hxlo : shiftOrigin n k ≤ shiftOrigin n k + i.val := Nat.le_add_right _ _
    have hxhi : shiftOrigin n k + i.val ≤ n.minFac - k - 1 := by
      unfold shiftOrigin; omega
    have hrow : row i = ∑ u : Fin r_cache, f u (shiftOrigin n k + i.val) • basis u := by
      ext j
      simp only [row, shiftEntry, shiftCoord, basis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact rep (shiftOrigin n k + i.val) hxlo hxhi (k - j.val) (by omega)
    rw [hrow]
    exact Submodule.sum_mem W fun u _ =>
      Submodule.smul_mem W _ (Submodule.subset_span ⟨u, rfl⟩)
  have hle : Submodule.span K (Set.range row) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
  have hfin1 : Module.finrank K (Submodule.span K (Set.range row)) = k + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfin2 : Module.finrank K W ≤ r_cache := by
    let Sfin : Finset (Fin (k + 1) → K) := Finset.univ.image basis
    have hrange : Set.range basis = (Sfin : Set (Fin (k + 1) → K)) := by
      ext x; simp [Sfin]
    have hle_card : Module.finrank K W ≤ Sfin.card := by
      have hW : W = Submodule.span K (Sfin : Set (Fin (k + 1) → K)) := by
        simp only [W, hrange]
      rw [hW]
      simpa using finrank_span_le_card (R := K) (Sfin : Set (Fin (k + 1) → K))
    have hcard : Sfin.card ≤ r_cache := (Finset.card_image_le).trans (by simp)
    exact hle_card.trans hcard
  have hmono : Module.finrank K (Submodule.span K (Set.range row)) ≤ Module.finrank K W :=
    Submodule.finrank_mono hle
  omega

/-- Dyadic corollary: for `2^(b + 1) < p_*(n)`, any offline separable linear cache needs
    at least `2^b + 1` components (exponential in the bit-width `b`). -/
theorem dyadic_rank_lower_bound {K : Type*} [Field K] (n b r_cache : ℕ)
    (hn : 2 ≤ n) (hp : 2 ^ (b + 1) < n.minFac)
    (f g : Fin r_cache → ℕ → K)
    (rep : ∀ x, shiftOrigin n (2 ^ b) ≤ x → x ≤ n.minFac - 2 ^ b - 1 → ∀ y ≤ 2 ^ b,
      (unitFlag n (x + y) (2 ^ b) : K) = ∑ u : Fin r_cache, f u x * g u y) :
    2 ^ b + 1 ≤ r_cache :=
  rank_lower_bound_field n (2 ^ b) r_cache hn
    (by rw [mul_comm, ← pow_succ]; exact hp) f g rep

end CacheBarriers
