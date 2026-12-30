import Std

namespace Splitting.Logic

/-- Five homogeneous quadratics. Their coefficients count repetitions. -/
def barrierForm (p r s x y : Int) : Int :=
  (y^2 - p*x^2) * (y^2 - r*x^2) * (y^2 - p*r*x^2) *
    (y^2 - s*x^2) * (y^2 - p*s*x^2)

def barrierValue (p r s t : Int) : Int := barrierForm p r s 1 t

/-- Both entries must belong to the same image. -/
def barrierTest (p r s : Int) (k : Nat) (d : Int) : Prop :=
  ∃ x y : Int, d ∣ x ∧ d ∣ y ∧ x ≠ 0 ∧
    barrierForm p r s x y ^ k = p ^ (2*k+1) * x ^ (10*k+1)

variable {p r s d x y u v g a b t : Int} {k : Nat}

theorem barrier_scale (p r s g x y : Int) :
    barrierForm p r s (g*x) (g*y) = g^10 * barrierForm p r s x y := by
  unfold barrierForm
  grind

theorem quadratic_residue (a x y : Int) : (y^2 - a*x^2) % x = y^2 % x := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  exact ⟨-a*x, by grind⟩

theorem residue_product (h : a % g = u % g) (e : b % g = v % g) :
    a*b % g = u*v % g := by
  rw [Int.mul_emod, h, e, ← Int.mul_emod]

theorem barrier_residue (p r s x y : Int) :
    barrierForm p r s x y % x = y^10 % x := by
  have h := residue_product (residue_product (residue_product (residue_product
    (quadratic_residue p x y) (quadratic_residue r x y)) (quadratic_residue (p*r) x y))
    (quadratic_residue s x y)) (quadratic_residue (p*s) x y)
  exact h.trans (congrArg (· % x) (by grind))

theorem barrier_reduced (cop : u.gcd v = 1) (h : u^10 ∣ barrierForm p r s u v) :
    u ∣ v := by
  have h1 : u ∣ u^10 := ⟨u^9, by grind⟩
  have h2 : u ∣ v^10 := Int.dvd_of_emod_eq_zero
    ((barrier_residue p r s u v).symm.trans (Int.emod_eq_zero_of_dvd (Int.dvd_trans h1 h)))
  have cp : u.natAbs.Coprime v.natAbs := cop
  have hd := Int.natAbs_dvd_natAbs.mpr h2
  rw [Int.natAbs_pow] at hd
  apply Int.natAbs_dvd_natAbs.mp
  rw [(cp.pow_right 10).eq_one_of_dvd hd]
  exact Nat.one_dvd _

/-- The apparent slope must be integral, with no prior condition on y. -/
theorem barrier_integral (hx : x ≠ 0) (h : x^10 ∣ barrierForm p r s x y) :
    x ∣ y := by
  let g : Int := x.gcd y
  have hg : g ≠ 0 := by
    have hv := Int.gcd_pos_of_ne_zero_left y hx
    unfold g
    omega
  have ex : g * (x / g) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)
  have ey : g * (y / g) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)
  have dv : (g * (x / g)) ^ 10 ∣ barrierForm p r s (g * (x / g)) (g * (y / g)) := by
    rw [ex, ey]
    exact h
  rw [barrier_scale, Int.mul_pow] at dv
  have reduced := Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero hg) dv
  have rel := barrier_reduced (Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left hx) reduced
  have both := Int.mul_dvd_mul_left g rel
  rw [ex, ey] at both
  exact both

theorem barrier_slope (hk : k ≠ 0) (hx : x ≠ 0)
    (eq : barrierForm p r s x y ^ k = a * x ^ (10*k+1)) :
    ∃ t : Int, y = x*t ∧ barrierValue p r s t ^ k = a*x := by
  have high : (x^10)^k ∣ barrierForm p r s x y ^ k := by
    rw [eq, ← Int.pow_mul, Int.pow_succ]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_right _ _)
  obtain ⟨t, ht⟩ := barrier_integral hx ((Int.pow_dvd_pow_iff hk).mp high)
  refine ⟨t, ht, ?_⟩
  have scale : barrierForm p r s x y = x^10 * barrierValue p r s t := by
    rw [ht, barrierValue, ← barrier_scale, Int.mul_one]
  rw [scale, Int.mul_pow, ← Int.pow_mul, Int.pow_succ] at eq
  apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero hx (m := 10*k))
  exact eq.trans (by ac_rfl)

theorem barrier_ray (h : barrierValue p r s t ^ k = a*x) :
    barrierForm p r s x (x*t) ^ k = a * x ^ (10*k+1) := by
  have scale : barrierForm p r s x (x*t) = x^10 * barrierValue p r s t := by
    rw [barrierValue, ← barrier_scale, Int.mul_one]
  rw [scale, Int.mul_pow, ← Int.pow_mul, h, Int.pow_succ]
  ac_rfl

/-- The only prime property needed for the upper obstruction. -/
def primeProduct (p : Int) : Prop :=
  ∀ a b : Int, p ∣ a*b → p ∣ a ∨ p ∣ b

theorem prime_power_base (hp : primeProduct p) (hk : k ≠ 0) (h : p ∣ a ^ k) :
    p ∣ a := by
  cases k with
  | zero => exact False.elim (hk rfl)
  | succ k =>
    clear hk
    induction k with
    | zero => simpa [Int.pow_one] using h
    | succ k ih =>
      rw [Int.pow_succ] at h
      exact (hp _ _ h).elim ih id

/-- One extra copy above the multiple of k forces an extra copy at the base. -/
theorem barrier_excess (hp : primeProduct p) (pn : p ≠ 0) (hk : k ≠ 0)
    {n : Nat} (h : p ^ (n*k+1) ∣ a ^ k) : p ^ (n+1) ∣ a := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Int.pow_one] at *
    exact prime_power_base hp hk h
  | succ n ih =>
    have h0 : p ∣ a ^ k := by
      rw [Int.pow_succ] at h
      exact Int.dvd_trans (Int.dvd_mul_left ..) h
    obtain ⟨b, rfl⟩ := prime_power_base hp hk h0
    rw [show n.succ*k+1 = k + (n*k+1) by rw [Nat.succ_mul]; omega,
      Int.pow_add, Int.mul_pow] at h
    have hi := ih (Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero pn) h)
    rw [Int.pow_succ p (n+1), Int.mul_comm]
    exact Int.mul_dvd_mul_left p hi

/-- Split off no more than k-1 copies. No choice of prime decomposition is used. -/
theorem barrier_tail (p d : Int) (k : Nat) (h : ¬ p ^ (k+1) ∣ d) :
    ∃ m : Int, ¬ p ∣ m ∧ d ∣ p^k*m := by
  induction k generalizing d with
  | zero =>
    refine ⟨d, by simpa [Int.pow_one] using h, ?_⟩
    rw [Int.pow_zero, Int.one_mul]
    exact Int.dvd_refl d
  | succ k ih =>
    by_cases z : p ∣ d
    · obtain ⟨b, rfl⟩ := z
      have nb : ¬ p^(k+1) ∣ b := fun yes =>
        h (by rw [Int.pow_succ p (k+1), Int.mul_comm]; exact Int.mul_dvd_mul_left _ yes)
      obtain ⟨m, n, dv⟩ := ih b nb
      refine ⟨m, n, ?_⟩
      rw [Int.pow_succ, Int.mul_comm (p^k), Int.mul_assoc]
      exact Int.mul_dvd_mul_left _ dv
    · exact ⟨d, z, Int.dvd_mul_left ..⟩

def barrierCap (p r s : Int) : Prop :=
  ∀ t : Int, ¬ p^4 ∣ barrierValue p r s t

def barrierRoots (p r s : Int) : Prop :=
  ∀ m : Int, ¬ p ∣ m → ∃ t : Int, p^3 * m ∣ barrierValue p r s t

theorem barrier_excludes (hp : primeProduct p) (pn : p ≠ 0) (hk : k ≠ 0)
    (cap : barrierCap p r s) (yes : barrierTest p r s k d) : ¬ p^k ∣ d := by
  intro bad
  obtain ⟨x, y, dx, _, hx, eq⟩ := yes
  obtain ⟨t, _, ray⟩ := barrier_slope hk hx eq
  apply cap t
  apply barrier_excess hp pn hk (n := 3)
  rw [ray, show 3*k+1 = 2*k+1+k by omega, Int.pow_add]
  exact Int.mul_dvd_mul_left _ (Int.dvd_trans bad dx)

theorem barrier_build (hk : k ≠ 0)
    (cap : barrierCap p r s) (roots : barrierRoots p r s) (h : ¬ p^k ∣ d) :
    barrierTest p r s k d := by
  cases k with
  | zero => exact False.elim (hk rfl)
  | succ k =>
    obtain ⟨m, n, dm⟩ := barrier_tail p d k h
    obtain ⟨t, root⟩ := roots m n
    have supply : p ^ (2*(k+1)+1) * d ∣ barrierValue p r s t ^ (k+1) := by
      apply Int.dvd_trans (Int.mul_dvd_mul_left _ dm)
      rw [← Int.mul_assoc, ← Int.pow_add, show 2*(k+1)+1+k = 3*(k+1) by omega,
          Int.pow_mul]
      apply Int.dvd_trans _ (Int.dvd_pow root)
      rw [Int.mul_pow]
      exact Int.mul_dvd_mul_left _ (by rw [Int.pow_succ]; exact Int.dvd_mul_left ..)
    obtain ⟨z, hz⟩ := supply
    rw [Int.mul_assoc] at hz
    have nonzero : barrierValue p r s t ≠ 0 :=
      fun zero => cap t (zero.symm ▸ Int.dvd_zero _)
    have hx : d*z ≠ 0 := by
      intro bad
      apply Int.pow_ne_zero nonzero (m := k+1)
      rw [hz, bad, Int.mul_zero]
    refine ⟨d*z, d*z*t, Int.dvd_mul_right .., ?_, hx, barrier_ray hz⟩
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_right ..)

/-- The unconditional algebraic equivalence with two explicit local hypotheses.
    Their admissible parameters are supplied by the block proof. -/
theorem barrier_local_iff (hp : primeProduct p) (pn : p ≠ 0) (hk : k ≠ 0)
    (cap : barrierCap p r s) (roots : barrierRoots p r s) :
    barrierTest p r s k d ↔ ¬ p^k ∣ d :=
  ⟨barrier_excludes hp pn hk cap, barrier_build hk cap roots⟩

/-- A block p absent from both factors is absent from their product. -/
theorem prime_avoids (hp : primeProduct p) (h : ¬ p ∣ a) (l : ¬ p ∣ b) :
    ¬ p ∣ a*b := fun h' => (hp _ _ h').elim h l

theorem prime_difference (h : p ∣ a) (l : ¬ p ∣ b) : ¬ p ∣ a - b := by
  intro bad
  have hd := Int.dvd_sub h bad
  rw [show a - (a - b) = b by omega] at hd
  exact l hd

theorem prime_other_difference (h : ¬ p ∣ a) (l : p ∣ b) : ¬ p ∣ a - b := by
  intro bad
  have hd := Int.dvd_add bad l
  rw [Int.sub_add_cancel] at hd
  exact h hd

theorem barrier_multiple (p r s t : Int) :
    barrierValue p r s (p*t) = p^3 *
      ((p*t^2 - 1) * ((p*t)^2 - r) * (p*t^2 - r) *
        ((p*t)^2 - s) * (p*t^2 - s)) := by
  unfold barrierValue barrierForm
  grind

def avoidsSquares (p r : Int) : Prop := ∀ t : Int, ¬ p ∣ t^2 - r

theorem avoids_zero (n : avoidsSquares p r) : ¬ p ∣ r := by
  intro h
  apply n 0
  exact Int.dvd_sub (by rw [show (0:Int)^2 = 0 by decide]; exact Int.dvd_zero _) h

/-- The odd case uses only the two nonsquare conditions and primality. -/
theorem barrier_cap_nonsquare (hp : primeProduct p) (pn : p ≠ 0) (pu : ¬ p ∣ 1)
    (nr : avoidsSquares p r) (ns : avoidsSquares p s) :
    barrierCap p r s := by
  intro t bad
  by_cases hit : p ∣ t
  · obtain ⟨z, rfl⟩ := hit
    rw [barrier_multiple, show (4:Nat) = 3 + 1 by rfl, Int.pow_succ p 3] at bad
    have hd := Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero pn) bad
    have dz := Int.dvd_mul_right p (z^2)
    exact prime_avoids hp (prime_avoids hp (prime_avoids hp (prime_avoids hp
      (prime_difference dz pu) (nr (p*z))) (prime_difference dz (avoids_zero nr)))
      (ns (p*z))) (prime_difference dz (avoids_zero ns)) hd
  · have miss : ¬ p ∣ t^2 := fun hv => hit (prime_power_base hp (by decide) hv)
    have hd := Int.dvd_trans (show p ∣ p^4 from ⟨p^3, by grind⟩) bad
    unfold barrierValue barrierForm at hd
    simp only [Int.one_pow, Int.mul_one] at hd
    exact prime_avoids hp (prime_avoids hp (prime_avoids hp (prime_avoids hp
      (prime_other_difference miss (Int.dvd_refl p)) (nr t))
      (prime_other_difference miss (Int.dvd_mul_right ..))) (ns t))
      (prime_other_difference miss (Int.dvd_mul_right ..)) hd

theorem barrier_mod (p r s t m : Int) :
    barrierValue p r s t % m = barrierValue p r s (t % m) % m := by
  have sq : t^2 % m = (t % m)^2 % m := by
    rw [show t^2 = t*t by grind, show (t%m)^2 = (t%m)*(t%m) by grind]
    exact Int.mul_emod .. 
  have sub (a : Int) : (t^2 - a) % m = ((t%m)^2 - a) % m := by
    rw [Int.sub_emod, sq, ← Int.sub_emod]
  unfold barrierValue barrierForm
  simp only [Int.one_pow, Int.mul_one]
  exact residue_product (residue_product (residue_product (residue_product
    (sub p) (sub r)) (sub (p*r))) (sub s)) (sub (p*s))

theorem barrier_prime_two : primeProduct 2 := by
  intro a b h
  have ha := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod] at ha
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  by_cases he : a%2 = 0
  · exact .inl he
  by_cases hf : b%2 = 0
  · exact .inr hf
  rw [show a%2 = 1 by omega, show b%2 = 1 by omega] at ha
  omega

theorem barrier_two_cap : barrierCap 2 3 5 := by
  intro t bad
  have all : ∀ i : Fin 16, barrierValue 2 3 5 i.val % 16 ≠ 0 := by decide
  have h : barrierValue 2 3 5 t % 16 = 0 := Int.emod_eq_zero_of_dvd bad
  rw [barrier_mod] at h
  let i : Fin 16 := ⟨(t%16).toNat, by omega⟩
  apply all i
  rw [show (i.val : Int) = t%16 by unfold i; simp; omega]
  exact h

theorem barrier_two_iff (hk : k ≠ 0) (roots : barrierRoots 2 3 5) :
    barrierTest 2 3 5 k d ↔ ¬ 2^k ∣ d :=
  barrier_local_iff barrier_prime_two (by decide) hk barrier_two_cap roots

end Splitting.Logic
