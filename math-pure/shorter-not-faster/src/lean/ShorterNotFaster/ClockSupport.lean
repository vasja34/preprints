module

public import Init

/-!
# Return times with restricted prime support

For a positive integer `D`, admitted clock ticks are divisors of powers of `D`.
Every coprime factor `h` cancels identically under all admitted ticks — even under
an arbitrary adaptive state-dependent selector — yielding exact survival fraction `1 / h`.
-/

@[expose] public section

namespace ShorterNotFaster

/-- A clock tick `t` is `D`-admitted when it divides some power `D^k`. -/
def Admitted (D t : Nat) : Prop := ∃ k : Nat, t ∣ D ^ k

theorem admitted_one (D : Nat) : Admitted D 1 :=
  ⟨0, Nat.one_dvd _⟩

theorem admitted_pos {D t : Nat} (hd : 0 < D) (ht : Admitted D t) : 0 < t := by
  obtain ⟨_, hk⟩ := ht
  exact Nat.pos_of_dvd_of_pos hk (Nat.pow_pos hd)

theorem admitted_product {D s t : Nat} (hs : Admitted D s) (ht : Admitted D t) :
    Admitted D (s * t) := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ := ht
  exact ⟨i + j, by rw [Nat.pow_add]; exact Nat.mul_dvd_mul hi hj⟩

theorem admitted_divisor {D s t : Nat} (hs : Admitted D s) (ht : t ∣ s) :
    Admitted D t := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨i, Nat.dvd_trans ht hi⟩

theorem admitted_exact_quotient {D s t : Nat} (hs : Admitted D s) (ht : t ∣ s) :
    Admitted D (s / t) :=
  admitted_divisor hs ⟨t, (Nat.div_mul_cancel ht).symm⟩

theorem cancel_once {D h x : Nat} (hc : Nat.gcd h D = 1) (hr : h ∣ D * x) :
    h ∣ x := by
  have w := Nat.dvd_gcd (Nat.dvd_mul_right h x) hr
  rw [Nat.gcd_mul_right, hc, Nat.one_mul] at w
  exact w

theorem cancel_power {D h x : Nat} (hc : Nat.gcd h D = 1) (k : Nat)
    (hr : h ∣ D ^ k * x) : h ∣ x := by
  induction k with
  | zero => simpa using hr
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at hr
    exact ih (cancel_once hc hr)

theorem cancel_time {D h t x : Nat} (hc : Nat.gcd h D = 1) (ht : Admitted D t) :
    h ∣ t * x ↔ h ∣ x := by
  obtain ⟨k, hk⟩ := ht
  constructor
  · intro hr
    exact cancel_power hc k (Nat.dvd_trans hr (Nat.mul_dvd_mul_right hk x))
  · intro hx
    exact Nat.dvd_trans hx (Nat.dvd_mul_left x t)

theorem identity_only {D h t : Nat} (hc : Nat.gcd h D = 1) (ht : Admitted D t)
    (hr : h ∣ t) : h = 1 := by
  apply Nat.eq_one_of_dvd_one
  exact (cancel_time hc ht).mp (by simpa using hr)

/-- Even an adaptive selector seeing arbitrary state `a : A` cannot defeat coprime cancellation. -/
theorem arbitrary_choice {A : Type} {D h x : Nat} (choose : A → Nat)
    (ad : ∀ a, Admitted D (choose a)) (hc : Nat.gcd h D = 1) (a : A) :
    h ∣ choose a * x ↔ h ∣ x :=
  cancel_time hc (ad a)

/-- Order `s * h` with admitted `s` and coprime `h` returns at some admitted tick iff `h ∣ x`. -/
theorem returns_iff {D s h x : Nat} (hs : Admitted D s) (hc : Nat.gcd h D = 1) :
    (∃ t, Admitted D t ∧ s * h ∣ t * x) ↔ h ∣ x := by
  constructor
  · rintro ⟨u, hu, hr⟩
    exact (cancel_time hc hu).mp (Nat.dvd_trans (Nat.dvd_mul_left h s) hr)
  · intro hx
    exact ⟨s, hs, Nat.mul_dvd_mul_left s hx⟩

/-- Returning states in `[0, h * s)` are parametrized uniquely by `[0, s)` (survival fraction `1 / h`). -/
theorem enumerate_returning {D s h x : Nat} (hs : Admitted D s) (hc : Nat.gcd h D = 1) (hp : 0 < h) :
    (x < h * s ∧ ∃ t, Admitted D t ∧ s * h ∣ t * x) ↔
    ∃ j, j < s ∧ x = h * j ∧ ∀ i : Nat, x = h * i → i = j := by
  rw [returns_iff hs hc]
  constructor
  · rintro ⟨hl, j, rfl⟩
    exact ⟨j, Nat.lt_of_mul_lt_mul_left hl, rfl,
      fun _ hi => (Nat.mul_left_cancel hp hi).symm⟩
  · rintro ⟨j, hj, rfl, _⟩
    exact ⟨Nat.mul_lt_mul_of_pos_left hj hp, Nat.dvd_mul_right h j⟩

end ShorterNotFaster
