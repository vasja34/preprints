module
public import BinomialPredicates.Staircase
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
namespace BinomialPredicates

/-- Excess mass strictly between `n.minFac` and `2 * n.minFac`. -/
def extraMass (n : ℕ) : ℕ :=
  divisorMass n (2 * n.minFac - 1) - n / n.minFac

theorem mass_monotone (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    divisorMass n a ≤ divisorMass n b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [divisorMass]
    split
    · exact le_trans ih (Nat.le_add_right _ _)
    · exact ih

theorem mass_split_extra (n : ℕ) (hn : 2 ≤ n) :
    divisorMass n (2 * n.minFac - 1) = n / n.minFac + extraMass n := by
  have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have hle : n.minFac ≤ 2 * n.minFac - 1 := by omega
  have hge := mass_monotone n hle
  rw [mass_at_minfac n hn] at hge
  unfold extraMass
  omega

/-- Auxiliary sum of `n / r` over divisors of `n` in `(n.minFac, k]`. -/
def upperMass (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if n.minFac < k + 1 ∧ k + 1 ∣ n then upperMass n k + n / (k + 1) else upperMass n k

theorem divisor_mass_eq_base_add_upper (n k : ℕ) (hn : 2 ≤ n) (hk : n.minFac ≤ k) :
    divisorMass n k = n / n.minFac + upperMass n k := by
  have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  induction k, hk using Nat.le_induction with
  | base =>
    rw [mass_at_minfac n hn]
    suffices upperMass n n.minFac = 0 by omega
    have hzero : ∀ m, m ≤ n.minFac → upperMass n m = 0 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hneg : ¬ (n.minFac < m + 1 ∧ m + 1 ∣ n) := by omega
        simp only [upperMass, hneg, ↓reduceIte]
        exact ihm (by omega)
    exact hzero n.minFac le_rfl
  | succ k h ih =>
    rw [divisorMass, upperMass]
    have hgt : n.minFac < k + 1 := by omega
    have h2 : 2 ≤ k + 1 := by omega
    by_cases hd : k + 1 ∣ n
    · have h1 : 2 ≤ k + 1 ∧ k + 1 ∣ n := ⟨h2, hd⟩
      have h2' : n.minFac < k + 1 ∧ k + 1 ∣ n := ⟨hgt, hd⟩
      simp only [h1, h2', and_self, ↓reduceIte]
      omega
    · have h1 : ¬ (2 ≤ k + 1 ∧ k + 1 ∣ n) := fun h' => hd h'.2
      have h2' : ¬ (n.minFac < k + 1 ∧ k + 1 ∣ n) := fun h' => hd h'.2
      simp only [h1, h2', ↓reduceIte]
      exact ih

theorem extra_mass_eq_upper (n : ℕ) (hn : 2 ≤ n) :
    extraMass n = upperMass n (2 * n.minFac - 1) := by
  have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have h := divisor_mass_eq_base_add_upper n (2 * n.minFac - 1) hn (by omega)
  unfold extraMass
  omega

theorem minfac_dvd_upper_mass (n k : ℕ) (hn : 2 ≤ n) (hk : k < 2 * n.minFac) :
    n.minFac ∣ upperMass n k := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  induction k with
  | zero => exact dvd_zero _
  | succ k ih =>
    rw [upperMass]
    split
    · rename_i h
      have hbad : ¬ n.Coprime (k + 1) := by
        intro hc
        have hd := Nat.dvd_gcd h.2 (dvd_refl _)
        rw [hc.gcd_eq_one, Nat.dvd_one] at hd
        have := hp.two_le
        omega
      obtain ⟨hq, hqd⟩ := nonunit_lt_double_minfac n (k + 1) (by omega) hk hbad
      have hne : n.minFac ≠ k + 1 := by omega
      have hco : n.minFac.Coprime (k + 1) := (hp.coprime_iff_not_dvd.mpr
        (fun e => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp e)))
      have hmul : n.minFac * (k + 1) ∣ n := hco.mul_dvd_of_dvd_of_dvd n.minFac_dvd hqd
      exact Nat.dvd_add (ih (by omega)) (Nat.dvd_div_of_mul_dvd (by rwa [Nat.mul_comm]))
    · exact ih (by omega)

theorem minfac_dvd_extra_mass (n : ℕ) (hn : 2 ≤ n) : n.minFac ∣ extraMass n := by
  have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  rw [extra_mass_eq_upper n hn]
  exact minfac_dvd_upper_mass n (2 * n.minFac - 1) hn (by omega)

/-- Exact boundary congruence at `k = 2 * n.minFac`, valid for every `n ≥ 2` (odd or even). -/
theorem boundary_formula (n : ℕ) (hn : 2 ≤ n) :
    2 * binomProbe n (2 * n.minFac) ≡
      2 + 2 * extraMass n + (n / n.minFac) * (n / n.minFac + 3) [MOD n] := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (show n ≠ 1 by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hstep : 2 * binomProbe n (2 * p) = (2 + n / p) * binomProbe n (2 * p - 1) := by
    apply Nat.mul_right_cancel hp.pos
    have hs := binom_step n (2 * p - 1)
    have heq : 2 * p - 1 + 1 = 2 * p := by omega
    rw [heq] at hs
    calc
      2 * binomProbe n (2 * p) * p = binomProbe n (2 * p) * (2 * p) := by ring
      _ = (n + 2 * p) * binomProbe n (2 * p - 1) := hs
      _ = (2 * p + (n / p) * p) * binomProbe n (2 * p - 1) := by
            rw [Nat.div_mul_cancel n.minFac_dvd, Nat.add_comm]
      _ = (2 + n / p) * binomProbe n (2 * p - 1) * p := by ring
  have hst := staircase n (2 * p - 1) hn (by omega)
  rw [mass_split_extra n hn] at hst
  have hmul : 2 * binomProbe n (2 * p) ≡
      (2 + n / p) * (1 + (n / p + extraMass n)) [MOD n] := by
    rw [hstep]
    exact hst.mul_left (2 + n / p)
  have hkill : n ∣ (n / p) * extraMass n := by
    obtain ⟨t, ht⟩ := minfac_dvd_extra_mass n hn
    refine ⟨t, ?_⟩
    calc
      (n / p) * extraMass n = (n / p) * (p * t) := by rw [ht]
      _ = (n / p * p) * t := by ring
      _ = n * t := by rw [Nat.div_mul_cancel n.minFac_dvd]
  apply hmul.trans
  calc
    (2 + n / p) * (1 + (n / p + extraMass n))
        = (2 + 2 * extraMass n + (n / p) * (n / p + 3)) + (n / p) * extraMass n := by ring
    _ ≡ 2 + 2 * extraMass n + (n / p) * (n / p + 3) [MOD n] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr hkill).add_left
          (2 + 2 * extraMass n + (n / p) * (n / p + 3))

theorem upper_mass_zero_iff (n k : ℕ) (hn : 2 ≤ n) (hk : k < 2 * n.minFac) :
    upperMass n k = 0 ↔ ∀ q, q.Prime → q ∣ n → n.minFac < q → k < q := by
  induction k with
  | zero =>
    simp only [upperMass, true_iff]
    intro q hq _ _
    exact hq.pos
  | succ k ih =>
    rw [upperMass]
    have ih' := ih (by omega)
    split
    · rename_i h
      have hpos : 0 < n / (k + 1) := Nat.div_pos (Nat.le_of_dvd (by omega) h.2) (by omega)
      constructor
      · intro hz; omega
      · intro hall
        have hbad : ¬ n.Coprime (k + 1) := by
          intro hc
          have hd := Nat.dvd_gcd h.2 (dvd_refl _)
          rw [hc.gcd_eq_one, Nat.dvd_one] at hd
          omega
        obtain ⟨hq, hqd⟩ := nonunit_lt_double_minfac n (k + 1) (by omega) hk hbad
        have := hall (k + 1) hq hqd h.1
        omega
    · rename_i h
      rw [ih']
      constructor
      · intro hall q hq hqd hgt
        by_cases he : q = k + 1
        · subst he; exact False.elim (h ⟨hgt, hqd⟩)
        · have := hall q hq hqd hgt; omega
      · intro hall q hq hqd hgt
        have := hall q hq hqd hgt; omega

theorem prime_pow_dvd_upper_except (n q k : ℕ) (hn : 2 ≤ n) (hq : q.Prime) (hqd : q ∣ n)
    (hgt : n.minFac < q) (hk : k < 2 * n.minFac) :
    q ^ n.factorization q ∣ upperMass n k ↔ k < q := by
  set e := n.factorization q
  have hepos : 0 < e := hq.factorization_pos_of_dvd (by omega) hqd
  have hqe : q ^ e ∣ n := Nat.ordProj_dvd n q
  have hnot : ¬ q ^ (e + 1) ∣ n := by
    intro hd
    have hle := (hq.pow_dvd_iff_le_factorization (show n ≠ 0 by omega)).mp hd
    omega
  induction k with
  | zero =>
    simp [upperMass, hq.pos]
  | succ k ih =>
    have ih' := ih (by omega)
    rw [upperMass]
    split
    · rename_i h
      by_cases heq : k + 1 = q
      · rw [heq]
        have hprev : q ^ e ∣ upperMass n k := ih'.mpr (by omega)
        constructor
        · intro hsum
          have hdiv : q ^ e ∣ n / q := (Nat.dvd_add_right hprev).mp hsum
          obtain ⟨t, ht⟩ := hdiv
          have hmul : q ^ (e + 1) ∣ n := by
            refine ⟨t, ?_⟩
            calc
              n = n / q * q := (Nat.div_mul_cancel hqd).symm
              _ = q ^ e * t * q := by rw [ht]
              _ = q ^ (e + 1) * t := by rw [pow_succ]; ring
          exact False.elim (hnot hmul)
        · intro hl; omega
      · have hbad : ¬ n.Coprime (k + 1) := by
          intro hc
          have hd := Nat.dvd_gcd h.2 (dvd_refl _)
          rw [hc.gcd_eq_one, Nat.dvd_one] at hd
          omega
        obtain ⟨hr, hrd⟩ := nonunit_lt_double_minfac n (k + 1) (by omega) hk hbad
        have hco : (q ^ e).Coprime (k + 1) :=
          (hq.coprime_iff_not_dvd.mpr
            (fun hd => heq ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd).symm)).pow_left e
        have hterm : q ^ e ∣ n / (k + 1) :=
          Nat.dvd_div_of_mul_dvd (by
            rw [Nat.mul_comm]
            exact hco.mul_dvd_of_dvd_of_dvd hqe hrd)
        refine (Nat.dvd_add_left hterm).trans (ih'.trans ?_)
        constructor <;> intro hlt <;> omega
    · rename_i h
      refine ih'.trans ?_
      constructor
      · intro hlt
        by_cases heq : q = k + 1
        · subst heq; exact False.elim (h ⟨hgt, hqd⟩)
        · omega
      · intro hlt; omega

/-- Complete odd-integer boundary collapse characterization at `k = 2 * n.minFac`. -/
theorem boundary_odd_iff (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    binomProbe n (2 * n.minFac) ≡ 1 [MOD n] ↔
      (∀ q, q.Prime → q ∣ n → n.minFac < q → 2 * n.minFac ≤ q) ∧
      n.minFac ∣ (n / n.minFac + 3) := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (show n ≠ 1 by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hco2 : n.Coprime 2 := by
    rw [Nat.coprime_two_right]
    exact hodd
  have hbf := boundary_formula n (by omega)
  constructor
  · intro hcol
    have h2 : 2 * binomProbe n (2 * p) ≡ 2 [MOD n] := by
      simpa using hcol.mul_left 2
    have hsum0 : n ∣ 2 * extraMass n + (n / p) * (n / p + 3) := by
      have heq : 2 + (2 * extraMass n + (n / p) * (n / p + 3)) ≡ 2 + 0 [MOD n] := by
        simpa [Nat.add_assoc, p] using hbf.symm.trans h2
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 2 heq)
    have hno : ∀ q, q.Prime → q ∣ n → p < q → 2 * p ≤ q := by
      intro q hq hqd hgt
      by_contra hlt
      set e := n.factorization q
      have hqe : q ^ e ∣ n := Nat.ordProj_dvd n q
      have hne : q ≠ p := by omega
      have hcoqp : (q ^ e).Coprime p :=
        (hq.coprime_iff_not_dvd.mpr
          (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd))).pow_left e
      have hqdiv : q ^ e ∣ n / p :=
        Nat.dvd_div_of_mul_dvd (by
          rw [Nat.mul_comm]
          exact hcoqp.mul_dvd_of_dvd_of_dvd hqe n.minFac_dvd)
      have h2ex : q ^ e ∣ 2 * extraMass n :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hqdiv _)).mp (dvd_trans hqe hsum0)
      have hqodd : q.Coprime 2 := by
        rw [Nat.coprime_two_right, Nat.odd_iff]
        by_contra hmod
        have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        have h2n : 2 ∣ n := dvd_trans h2q hqd
        obtain ⟨k, hk⟩ := hodd
        obtain ⟨m, hm⟩ := h2n
        omega
      have hex : q ^ e ∣ extraMass n := (hqodd.pow_left e).dvd_of_dvd_mul_left h2ex
      rw [extra_mass_eq_upper n (by omega)] at hex
      have hcontra := (prime_pow_dvd_upper_except n q (2 * p - 1) (by omega) hq hqd hgt (by omega)).mp hex
      omega
    have hex0 : extraMass n = 0 := by
      rw [extra_mass_eq_upper n (by omega)]
      exact (upper_mass_zero_iff n (2 * p - 1) (by omega) (by omega)).mpr (fun q hq hqd hgt => by
        have := hno q hq hqd hgt; omega)
    rw [hex0, mul_zero, zero_add] at hsum0
    have hpos : 0 < n / p := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
    have hdvd : p ∣ n / p + 3 := by
      have hdiv : (n / p) * p ∣ (n / p) * (n / p + 3) := by
        rwa [Nat.div_mul_cancel n.minFac_dvd]
      exact (Nat.mul_dvd_mul_iff_left hpos).mp hdiv
    exact ⟨hno, hdvd⟩
  · rintro ⟨hno, hdvd⟩
    have hex0 : extraMass n = 0 := by
      rw [extra_mass_eq_upper n (by omega)]
      exact (upper_mass_zero_iff n (2 * p - 1) (by omega) (by omega)).mpr (fun q hq hqd hgt => by
        have := hno q hq hqd hgt; omega)
    have hndvd : n ∣ (n / p) * (n / p + 3) := by
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, ?_⟩
      calc
        (n / p) * (n / p + 3) = (n / p) * (p * t) := by rw [ht]
        _ = (n / p * p) * t := by ring
        _ = n * t := by rw [Nat.div_mul_cancel n.minFac_dvd]
    have h2 : 2 * binomProbe n (2 * p) ≡ 2 * 1 [MOD n] := by
      rw [hex0, mul_zero, add_zero] at hbf
      apply hbf.trans
      simpa using (Nat.modEq_zero_iff_dvd.mpr hndvd).add_left 2
    exact Nat.ModEq.cancel_left_of_coprime hco2 h2

/-- Complete even-integer boundary collapse characterization at `k = 4`: `n ≡ 2 or 10 (mod 24)`. -/
theorem boundary_even_iff (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    binomProbe n (2 * n.minFac) ≡ 1 [MOD n] ↔ n % 24 = 2 ∨ n % 24 = 10 := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hmin : (m + m).minFac = 2 := by
    have h2 : 2 ∣ m + m := ⟨m, by ring⟩
    exact le_antisymm (Nat.minFac_le_of_dvd (by decide) h2)
      (Nat.minFac_prime (by omega)).two_le
  rw [hmin]
  have hbinom : 24 * binomProbe (m + m) 4 = (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) := by
    have h0 : binomProbe (m + m) 0 = 1 := by simp [binomProbe]
    have h1 : binomProbe (m + m) 1 * 1 = (2 * m + 1) * 1 := by
      have := binom_step (m + m) 0; rw [h0] at this; linarith
    have h2 : binomProbe (m + m) 2 * 2 = (2 * m + 2) * binomProbe (m + m) 1 := by
      have := binom_step (m + m) 1; linarith
    have h3 : binomProbe (m + m) 3 * 3 = (2 * m + 3) * binomProbe (m + m) 2 := by
      have := binom_step (m + m) 2; linarith
    have h4 : binomProbe (m + m) 4 * 4 = (2 * m + 4) * binomProbe (m + m) 3 := by
      have := binom_step (m + m) 3; linarith
    calc
      24 * binomProbe (m + m) 4 = 6 * (binomProbe (m + m) 4 * 4) := by ring
      _ = 2 * (2 * m + 4) * (binomProbe (m + m) 3 * 3) := by rw [h4]; ring
      _ = (2 * m + 4) * (2 * m + 3) * (binomProbe (m + m) 2 * 2) := by rw [h3]; ring
      _ = (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (binomProbe (m + m) 1 * 1) := by rw [h2]; ring
      _ = (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) := by rw [h1]; ring
  have hge : 1 ≤ binomProbe (m + m) 4 := by
    have hp1 : 24 ≤ (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) := by
      have h12 : 30 ≤ (2 * m + 4) * (2 * m + 3) := by nlinarith
      have h34 : 12 ≤ (2 * m + 2) * (2 * m + 1) := by nlinarith
      nlinarith
    omega
  have hsub : 24 * (binomProbe (m + m) 4 - 1) =
      4 * m * (4 * m ^ 3 + 20 * m ^ 2 + 35 * m + 25) := by
    have h1 : 24 * (binomProbe (m + m) 4 - 1) + 24 = 24 * binomProbe (m + m) 4 := by omega
    have h2 : 4 * m * (4 * m ^ 3 + 20 * m ^ 2 + 35 * m + 25) + 24 =
        (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) := by ring
    omega
  have hmod : binomProbe (m + m) 4 ≡ 1 [MOD m + m] ↔ m + m ∣ binomProbe (m + m) 4 - 1 := by
    constructor
    · intro h
      have h1 : binomProbe (m + m) 4 - 1 + 1 = binomProbe (m + m) 4 := by omega
      have hzero : binomProbe (m + m) 4 - 1 ≡ 0 [MOD m + m] := by
        apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
        simpa [h1] using h
      exact Nat.modEq_zero_iff_dvd.mp hzero
    · intro hd
      have h1 : binomProbe (m + m) 4 = binomProbe (m + m) 4 - 1 + 1 := by omega
      rw [h1]
      exact (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  rw [hmod]
  have hdvd_iff : (m + m) ∣ binomProbe (m + m) 4 - 1 ↔
      12 ∣ 4 * m ^ 3 + 20 * m ^ 2 + 35 * m + 25 := by
    have hmul_iff : (m + m) ∣ binomProbe (m + m) 4 - 1 ↔
        24 * (m + m) ∣ 24 * (binomProbe (m + m) 4 - 1) :=
      (Nat.mul_dvd_mul_iff_left (by decide : 0 < 24)).symm
    rw [hmul_iff, hsub]
    have heq : 24 * (m + m) = 4 * m * 12 := by ring
    rw [heq]
    exact Nat.mul_dvd_mul_iff_left (by omega : 0 < 4 * m)
  rw [hdvd_iff]
  have h12 : 12 ∣ 4 * m ^ 3 + 20 * m ^ 2 + 35 * m + 25 ↔ m % 12 = 1 ∨ m % 12 = 5 := by
    have hrem : (4 * m ^ 3 + 20 * m ^ 2 + 35 * m + 25) % 12 =
        (4 * (m % 12) ^ 3 + 20 * (m % 12) ^ 2 + 35 * (m % 12) + 25) % 12 := by
      have hm12 : m = 12 * (m / 12) + m % 12 := (Nat.div_add_mod m 12).symm
      set q := m / 12
      set r := m % 12
      have : 4 * (12 * q + r) ^ 3 + 20 * (12 * q + r) ^ 2 + 35 * (12 * q + r) + 25 =
          (4 * r ^ 3 + 20 * r ^ 2 + 35 * r + 25) +
          12 * (576 * q ^ 3 + 144 * q ^ 2 * r + 12 * q * r ^ 2 + 240 * q ^ 2 + 40 * q * r + 35 * q) := by ring
      rw [hm12, this, Nat.add_mul_mod_self_left]
    rw [Nat.dvd_iff_mod_eq_zero, hrem]
    have hdec : ∀ r : Fin 12,
        (4 * r.1 ^ 3 + 20 * r.1 ^ 2 + 35 * r.1 + 25) % 12 = 0 ↔ r.1 = 1 ∨ r.1 = 5 := by
      decide
    exact hdec ⟨m % 12, Nat.mod_lt m (by decide)⟩
  rw [h12]
  omega

/-- Among all prime squares `p^2` (odd or even), `9 = 3^2` is the unique boundary collapse at `2p`. -/
theorem prime_square_collapse_iff (p : ℕ) (hp : p.Prime) :
    binomProbe (p * p) (2 * (p * p).minFac) ≡ 1 [MOD p * p] ↔ p = 3 := by
  have hmin : (p * p).minFac = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_mul_right p p))
    have hmp := Nat.minFac_prime (show p * p ≠ 1 by have := hp.two_le; nlinarith)
    rcases hmp.dvd_mul.mp (p * p).minFac_dvd with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hmp hp).mp h).symm.le
    · exact ((Nat.prime_dvd_prime_iff_eq hmp hp).mp h).symm.le
  by_cases hp2 : p = 2
  · subst hp2
    have : ¬ binomProbe 4 (2 * (2 * 2).minFac) ≡ 1 [MOD 4] := by decide
    simp [this]
  · have hodd_p : Odd p := hp.odd_of_ne_two hp2
    have hodd : Odd (p * p) := hodd_p.mul hodd_p
    have h3 : 3 ≤ p * p := by have := hp.two_le; nlinarith
    rw [boundary_odd_iff (p * p) h3 hodd, hmin, Nat.mul_div_cancel _ hp.pos]
    constructor
    · rintro ⟨_, hd⟩
      have hd3 : p ∣ 3 := (Nat.dvd_add_right (dvd_refl p)).mp hd
      have := Nat.le_of_dvd (by decide) hd3
      have := hp.two_le
      omega
    · rintro rfl
      refine ⟨?_, by decide⟩
      intro q hq hqd hgt
      rcases hq.dvd_mul.mp hqd with h | h <;> {
        have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
        omega
      }

/-- Complete boundary collapse criterion for odd semiprimes `p * q` (`p < q`). -/
theorem semiprime_collapse_iff (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hodd : Odd p) :
    binomProbe (p * q) (2 * (p * q).minFac) ≡ 1 [MOD p * q] ↔
      5 ≤ p ∧ 2 * p < q ∧ p ∣ q + 3 := by
  have hmin : (p * q).minFac = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_mul_right p q))
    have hmp := Nat.minFac_prime (show p * q ≠ 1 by have := hp.two_le; have := hq.two_le; nlinarith)
    rcases hmp.dvd_mul.mp (p * q).minFac_dvd with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hmp hp).mp h).symm.le
    · exact le_trans hpq.le ((Nat.prime_dvd_prime_iff_eq hmp hq).mp h).symm.le
  have hqodd : Odd q := hq.odd_of_ne_two (by have := hp.two_le; omega)
  have h3 : 3 ≤ p * q := by have := hp.two_le; have := hq.two_le; nlinarith
  rw [boundary_odd_iff (p * q) h3 (hodd.mul hqodd), hmin, Nat.mul_div_cancel_left q hp.pos]
  constructor
  · rintro ⟨hno, hd⟩
    have hge2p : 2 * p ≤ q := hno q hq (Nat.dvd_mul_left q p) hpq
    have hgt2p : 2 * p < q := by
      by_contra heq
      have hq2p : q = 2 * p := by omega
      have : ¬ Even q := Nat.not_even_iff_odd.mpr hqodd
      exact this ⟨p, by omega⟩
    have hp5 : 5 ≤ p := by
      have hp2 := hp.two_le
      by_cases h3p : p = 3
      · subst h3p
        have hdq : 3 ∣ q := (Nat.dvd_add_left (dvd_refl 3)).mp hd
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hdq
        omega
      · obtain ⟨k, hk⟩ := hodd
        omega
    exact ⟨hp5, hgt2p, hd⟩
  · rintro ⟨_, hgt2p, hd⟩
    refine ⟨?_, hd⟩
    intro r hr hrd hgt
    rcases hr.dvd_mul.mp hrd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hr hp).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp h; omega

end BinomialPredicates
