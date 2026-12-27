module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace DensityBarriers

/-- Evaluate an integer polynomial given in ascending coefficient order. -/
def ev (n : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + n * ev n cs

/-- Homogenized polynomial evaluation `v^(d+1) * F(x / v)` avoiding division by `v`. -/
def hom (x v : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c * v ^ (cs.length + 1) + x * hom x v cs

/-- Substituting `x = v * n` recovers `v^len * F(n)` exactly. -/
theorem substitution (n v : ℤ) (cs : List ℤ) :
    hom (v * n) v cs = v ^ cs.length * ev n cs := by
  induction cs with
  | nil => simp [ev, hom]
  | cons c cs ih =>
    simp only [ev, hom, List.length_cons, ih, pow_succ]
    ring

/-- Congruent inputs `x ≡ y (mod m)` produce congruent homogenized values `hom x v cs ≡ hom y v cs (mod m)`. -/
theorem stable (m x y v : ℤ) (cs : List ℤ) (h : m ∣ x - y) :
    m ∣ hom x v cs - hom y v cs := by
  induction cs with
  | nil => simp [hom]
  | cons c cs ih =>
    rcases ih with ⟨r, hr⟩
    obtain ⟨k, hk⟩ := h
    refine ⟨x * r + k * hom y v cs, ?_⟩
    simp only [hom]
    rw [mul_add, ← mul_assoc, mul_comm m x, mul_assoc x m r, ← hr, ← mul_assoc m k, ← hk]
    ring

/-- Variable elimination: any modulus dividing both `u*p - v*q` and `F(p*q)` divides `hom (u*p^2) v cs`, independent of `q`. -/
theorem eliminate (m p q u v : ℤ) (cs : List ℤ) (h : m ∣ u * p - v * q)
    (f : m ∣ ev (p * q) cs) : m ∣ hom (u * p * p) v cs := by
  have e : m ∣ u * p * p - v * (p * q) := by
    rw [show u * p * p - v * (p * q) = (u * p - v * q) * p by ring]
    exact dvd_mul_of_dvd_left h _
  have d := stable m (u * p * p) (v * (p * q)) v cs e
  rw [substitution] at d
  have g := Int.dvd_add d (dvd_mul_of_dvd_right f (v ^ cs.length))
  simpa using g

/-- Linear neighbor elimination: `m ∣ u*p - v*q` and `m ∣ k*(p*q) + c` imply `m ∣ k*u*p^2 + v*c`. -/
theorem neighbor (m p q u v k c : ℤ) (h : m ∣ u * p - v * q)
    (f : m ∣ k * (p * q) + c) : m ∣ k * u * p * p + v * c := by
  rw [show k * u * p * p + v * c = k * p * (u * p - v * q) + v * (k * (p * q) + c) by ring]
  exact Int.dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right f _)

/-- Conjugate gap identity `(u*p - v*q)^2 = (u*p + v*q)^2 - 4*(u*v)*(p*q)`. -/
theorem gap_identity (p q u v : ℤ) :
    (u * p - v * q) ^ 2 = (u * p + v * q) ^ 2 - 4 * (u * v) * (p * q) := by ring

/-- Short-cofactor bound: a witness `m ∣ u*p - v*q` in window `t - z ≤ 2*k*m^2` forces cofactor `r^2 ≤ 16*k*U*X`. -/
theorem short_cofactor (p q u v t z m k U X r : ℤ)
    (hu : 0 ≤ u * p + v * q + z) (hm : 0 < m) (hk : 0 ≤ k)
    (target : t = u * p + v * q) (bound : t + z ≤ 8 * U * X)
    (lower : z * z ≤ 4 * (u * v) * (p * q))
    (window : t - z ≤ 2 * k * m ^ 2) (factor : u * p - v * q = m * r) :
    r ^ 2 ≤ 16 * k * U * X := by
  have e := mul_le_mul window bound (by rw [target]; exact hu)
    (mul_nonneg (mul_nonneg (by decide) hk) (sq_nonneg _))
  have g := gap_identity p q u v
  rw [factor, ← target] at g
  have h : m ^ 2 * r ^ 2 ≤ m ^ 2 * (16 * k * U * X) := by nlinarith only [g, e, lower]
  exact le_of_mul_le_mul_left h (pow_pos hm _)

/-- Square-address equivalence modulo `m^2`: `t^2 ≡ u*v*(p*q) [MOD m^2] ↔ m^2 ∣ y^2`. -/
theorem address (p q u v m y t : ℕ) (sum : u * p + v * q = 2 * t)
    (diff : u * p = v * q + 2 * y) :
    t * t ≡ u * v * (p * q) [MOD m * m] ↔ m * m ∣ y * y := by
  have e : t = v * q + y := by omega
  have h : t * t = u * v * (p * q) + y * y := by
    rw [e, show u * v * (p * q) = u * p * (v * q) by ring, diff]
    ring
  rw [h]
  constructor
  · intro k
    have a := (Nat.modEq_iff_dvd' (show u * v * (p * q) ≤ u * v * (p * q) + y * y by omega)).mp k.symm
    simpa using a
  · intro k
    exact ((Nat.modEq_iff_dvd' (show u * v * (p * q) ≤ u * v * (p * q) + y * y by omega)).mpr
      (by simpa using k)).symm

/-- For distinct primes `p, q` and `0 < u < q`, the weighted difference `u*p - v*q` cannot vanish. -/
theorem distinct_primes_nonzero_diff (p q u v : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hu0 : 0 < u) (huq : u < q) : u * p ≠ v * q := by
  intro heq
  have hdvd : q ∣ u * p := ⟨v, by linarith⟩
  rcases hq.dvd_mul.mp hdvd with hqu | hqp
  · have := Nat.le_of_dvd hu0 hqu
    omega
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm

end DensityBarriers
