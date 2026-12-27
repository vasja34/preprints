module
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace BinomialPredicates

/-- Binomial probe coefficient `C(n, k) = (n + k).choose k`. -/
def binomProbe (n k : ℕ) : ℕ := (n + k).choose k

/-- Sum of `n / r` over divisors `2 ≤ r ≤ k` of `n` (all prime when `k < 2 * n.minFac`). -/
def divisorMass (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if 2 ≤ k + 1 ∧ k + 1 ∣ n then divisorMass n k + n / (k + 1) else divisorMass n k

/-- Every nonunit index strictly below `2 * n.minFac` is a prime divisor of `n`. -/
theorem nonunit_lt_double_minfac (n i : ℕ) (hi : 0 < i) (h : i < 2 * n.minFac)
    (bad : ¬ n.Coprime i) : i.Prime ∧ i ∣ n := by
  by_contra hc
  apply bad
  apply Nat.coprime_of_dvd
  intro d hd dn di
  have dle := Nat.minFac_le_of_dvd hd.two_le dn
  have e := Nat.eq_of_dvd_of_lt_two_mul hi.ne' di (by omega)
  exact hc (e.symm ▸ (show d.Prime ∧ d ∣ n from ⟨hd, dn⟩))

theorem binom_step (n i : ℕ) : binomProbe n (i + 1) * (i + 1) = (n + (i + 1)) * binomProbe n i := by
  have h := Nat.add_one_mul_choose_eq (n + i) i
  simpa [binomProbe, Nat.add_assoc] using h.symm

theorem unit_step (n i : ℕ) (u : n.Coprime (i + 1)) :
    binomProbe n (i + 1) ≡ binomProbe n i [MOD n] := by
  apply Nat.ModEq.cancel_right_of_coprime (show n.gcd (i + 1) = 1 from u)
  rw [binom_step, Nat.add_mul, Nat.mul_comm (i + 1)]
  simp [Nat.ModEq]

theorem divisor_jump (n i : ℕ) (d : i + 1 ∣ n) :
    binomProbe n (i + 1) = binomProbe n i * (1 + n / (i + 1)) := by
  apply Nat.mul_right_cancel (show 0 < i + 1 by omega)
  rw [binom_step, Nat.mul_assoc, Nat.add_mul 1, one_mul, Nat.div_mul_cancel d]
  ring

theorem future_prime_dvd_mass (n k q : ℕ) (qp : q.Prime) (qd : q ∣ n) (hk : k < q) :
    q ∣ divisorMass n k := by
  induction k with
  | zero => exact dvd_zero _
  | succ k ih =>
    rw [divisorMass]
    split
    · rename_i h
      have co : (k + 1).Coprime q := (qp.coprime_iff_not_dvd.mpr
        (fun e => (not_le.mpr hk) (Nat.le_of_dvd (by omega) e))).symm
      exact Nat.dvd_add (ih (by omega))
        (Nat.dvd_div_of_mul_dvd (co.mul_dvd_of_dvd_of_dvd h.2 qd))
    · exact ih (by omega)

/-- Full binomial staircase on the safe window `[0, 2 * n.minFac)`. -/
theorem staircase (n k : ℕ) (hn : 2 ≤ n) (hk : k < 2 * n.minFac) :
    binomProbe n k ≡ 1 + divisorMass n k [MOD n] := by
  have _ := hn
  induction k with
  | zero => simp [divisorMass, binomProbe, Nat.ModEq]
  | succ k ih =>
    specialize ih (by omega)
    rw [divisorMass]
    by_cases u : n.Coprime (k + 1)
    · have h : ¬ (2 ≤ k + 1 ∧ k + 1 ∣ n) := by
        rintro ⟨le, d⟩
        have hit := Nat.dvd_gcd d (dvd_refl (k + 1))
        rw [show n.gcd (k + 1) = 1 from u] at hit
        have := Nat.le_of_dvd (by decide : 0 < 1) hit
        omega
      simp only [h, ↓reduceIte]
      exact (unit_step n k u).trans ih
    · obtain ⟨qp, qd⟩ := nonunit_lt_double_minfac n (k + 1) (by omega) hk u
      have hpos : 2 ≤ k + 1 ∧ k + 1 ∣ n := ⟨qp.two_le, qd⟩
      simp only [hpos, and_self, ↓reduceIte]
      rw [divisor_jump n k qd]
      apply (ih.mul_right (1 + n / (k + 1))).trans
      have dz : n ∣ divisorMass n k * (n / (k + 1)) := by
        obtain ⟨a, ha⟩ := future_prime_dvd_mass n k (k + 1) qp qd (by omega)
        refine ⟨a, ?_⟩
        rw [ha, Nat.mul_right_comm, Nat.mul_div_cancel' qd]
      calc
        _ = 1 + (divisorMass n k + n / (k + 1)) + divisorMass n k * (n / (k + 1)) := by ring
        _ ≡ 1 + (divisorMass n k + n / (k + 1)) [MOD n] := by
          simpa using ((Nat.modEq_zero_iff_dvd.mpr dz).add_left
            (1 + (divisorMass n k + n / (k + 1))))

theorem mass_below_minfac (n k : ℕ) (hk : k < n.minFac) : divisorMass n k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hneg : ¬ (2 ≤ k + 1 ∧ k + 1 ∣ n) := fun h =>
      (not_le.mpr hk) (Nat.minFac_le_of_dvd h.1 h.2)
    simp only [divisorMass, hneg, ↓reduceIte]
    exact ih (by omega)

theorem mass_at_minfac (n : ℕ) (hn : 2 ≤ n) : divisorMass n n.minFac = n / n.minFac := by
  have hp := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have e : n.minFac = n.minFac - 1 + 1 := by omega
  have hpos : 2 ≤ n.minFac - 1 + 1 ∧ n.minFac - 1 + 1 ∣ n := by rw [← e]; exact ⟨hp, n.minFac_dvd⟩
  conv => lhs; arg 2; rw [e]
  simp only [divisorMass, hpos, and_self, ↓reduceIte]
  rw [mass_below_minfac _ _ (by omega), Nat.zero_add, ← e]

theorem mass_bounds (n k : ℕ) (hn : 2 ≤ n) (hk : n.minFac ≤ k) :
    0 < divisorMass n k ∧
    (n.minFac + 1) * divisorMass n k ≤ n + n / n.minFac + (k - n.minFac) * n := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [mass_at_minfac n hn, Nat.add_mul, Nat.mul_div_cancel' n.minFac_dvd, one_mul]
    exact ⟨Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_prime (by omega)).pos, by simp⟩
  | succ k h ih =>
    have e : k + 1 - n.minFac = k - n.minFac + 1 := by omega
    rw [divisorMass, e, Nat.add_mul (k - n.minFac), one_mul]
    split
    · rename_i hkd
      have hmul : (n.minFac + 1) * (n / (k + 1)) ≤ n := by
        apply le_trans (Nat.mul_le_mul_right _ (show n.minFac + 1 ≤ k + 1 by omega))
        exact le_of_eq (Nat.mul_div_cancel' hkd.2)
      rw [Nat.mul_add]
      exact ⟨Nat.add_pos_left ih.1 _, by omega⟩
    · constructor <;> omega

theorem mass_no_wrap (n k : ℕ) (hn : 2 ≤ n) (hk : k < 2 * n.minFac) :
    divisorMass n k < n := by
  by_cases low : k < n.minFac
  · rw [mass_below_minfac _ _ low]; omega
  have h := (mass_bounds n k hn (by omega)).2
  have aux : n / n.minFac < n := Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt
  have e := Nat.mul_le_mul_right n (show k - n.minFac + 1 ≤ n.minFac by omega)
  rw [Nat.add_mul, one_mul] at e
  apply Nat.lt_of_mul_lt_mul_left (a := n.minFac + 1)
  rw [Nat.add_mul _ _ n, one_mul]
  omega

/-- Exact 1-bit threshold characterization on the safe window `k < 2 * n.minFac`. -/
theorem threshold_iff (n k : ℕ) (hn : 2 ≤ n) (hk : k < 2 * n.minFac) :
    ¬ binomProbe n k ≡ 1 [MOD n] ↔ n.minFac ≤ k := by
  have h := staircase n k hn hk
  constructor
  · intro ne
    by_contra he
    rw [mass_below_minfac _ _ (by omega), add_zero] at h
    exact ne h
  · intro le eq
    have x : divisorMass n k ≡ 0 [MOD n] := by
      apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1)
      simpa using h.symm.trans eq
    exact (not_le.mpr (mass_no_wrap _ _ hn hk))
      (Nat.le_of_dvd (mass_bounds _ _ hn le).1 (Nat.modEq_zero_iff_dvd.mp x))

/-- Oracle predicate interface and safety validity on `[0, 2 * n.minFac)`. -/
abbrev Sensor := ℕ → ℕ → Bool

def binomSensor : Sensor := fun n k => decide (binomProbe n k % n ≠ 1 % n)

def facSensor : Sensor := fun n k => decide (n.gcd k.factorial ≠ 1)

def SafeValid (s : Sensor) : Prop :=
  ∀ n k, 2 ≤ n → k < 2 * n.minFac → (s n k = true ↔ n.minFac ≤ k)

theorem binom_sensor_valid : SafeValid binomSensor := by
  intro n k hn hk
  simpa [binomSensor, Nat.ModEq] using threshold_iff n k hn hk

theorem fac_sensor_all (n k : ℕ) (hn : 2 ≤ n) :
    facSensor n k = true ↔ n.minFac ≤ k := by
  simp only [facSensor, decide_eq_true_eq]
  constructor
  · intro h
    by_contra high
    have t : k < n.minFac := by omega
    suffices n.Coprime k.factorial from h this
    clear h high
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ]
      exact (Nat.coprime_of_lt_minFac (by omega) t).mul_right (ih (by omega))
  · intro le e
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hit := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos le)
    rw [e] at hit
    exact hp.ne_one (Nat.dvd_one.mp hit)

theorem fac_sensor_valid : SafeValid facSensor := fun n k hn _ => fac_sensor_all n k hn

theorem sensor_agreement (n k : ℕ) (hn : 2 ≤ n) (hk : k < 2 * n.minFac) :
    binomSensor n k = facSensor n k := by
  exact Bool.eq_iff_iff.mpr ((binom_sensor_valid n k hn hk).trans (fac_sensor_all n k hn).symm)

/-- First-order dual-number jet coefficient `P'_k(0)` for `P_k(X) = ∏_{j=1}^k (j + X)`. -/
def jetTangent : ℕ → ℕ
  | 0 => 0
  | i + 1 => (i + 1) * jetTangent i + i.factorial

theorem jet_congruence (n k : ℕ) :
    binomProbe n k * k.factorial ≡ k.factorial + n * jetTangent k [MOD n ^ 2] := by
  induction k with
  | zero => simp [binomProbe, jetTangent, Nat.ModEq]
  | succ k ih =>
    rw [Nat.factorial_succ, ← Nat.mul_assoc, binom_step, Nat.mul_assoc]
    apply (ih.mul_left (n + (k + 1))).trans
    have dz : n ^ 2 * jetTangent k ≡ 0 [MOD n ^ 2] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right ..)
    rw [jetTangent]
    calc
      _ = (k + 1) * k.factorial + n * ((k + 1) * jetTangent k + k.factorial) +
            n ^ 2 * jetTangent k := by ring
      _ ≡ _ [MOD n ^ 2] := by simp

theorem split_factorial_safe (n k : ℕ) (hk : k < 2 * n.minFac) :
    ∃ g a, g ∣ n ∧ k.factorial = g * a ∧ n.Coprime a := by
  induction k with
  | zero => exact ⟨1, 1, one_dvd _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨g, a, d, eq, co⟩ := ih (by omega)
    by_cases h : n.Coprime (k + 1)
    · refine ⟨g, (k + 1) * a, d, ?_, h.mul_right co⟩
      rw [Nat.factorial_succ, eq]; ring
    · obtain ⟨pr, div⟩ := nonunit_lt_double_minfac n _ (by omega) hk h
      have c : (k + 1).Coprime k.factorial := by
        have v := (fac_sensor_all (k + 1) k pr.two_le).not.mpr
          (by rw [pr.minFac_eq]; omega)
        simp [facSensor] at v
        exact v
      rw [eq, Nat.coprime_mul_iff_right] at c
      refine ⟨(k + 1) * g, a, c.1.mul_dvd_of_dvd_of_dvd div d, ?_, co⟩
      rw [Nat.factorial_succ, eq, Nat.mul_assoc]

/-- Unique decoding of `C(n, k) mod n` from the dual-number lift modulo `n^2`. -/
theorem jet_decode (n k g a z : ℕ) (hn : 0 < n) (hg : g ∣ n)
    (ha : k.factorial = g * a) (hu : n.Coprime a)
    (hz : a * z ≡ a + (n / g) * jetTangent k [MOD n]) :
    binomProbe n k ≡ z [MOD n] := by
  have h := (jet_congruence n k).of_dvd (show g * n ∣ n ^ 2 by
    rw [pow_two]; exact Nat.mul_dvd_mul hg (dvd_refl _))
  rw [ha, Nat.mul_comm (binomProbe n k), Nat.mul_assoc] at h
  have eq : g * a + n * jetTangent k = g * (a + (n / g) * jetTangent k) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' hg]
  rw [eq] at h
  have val := Nat.ModEq.mul_left_cancel' (Nat.pos_of_dvd_of_pos hg hn).ne' h
  exact Nat.ModEq.cancel_left_of_coprime hu (val.trans hz.symm)

end BinomialPredicates
