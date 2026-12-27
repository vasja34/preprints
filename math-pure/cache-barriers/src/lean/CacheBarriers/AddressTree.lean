module

public import CacheBarriers.SlidingCounter

@[expose] public section

/-!
# 2-Adic Address Trees, Quadratic Newton Lift, and Steinfeld-Zheng Reconciliation

Formalizes Theorem 2(b):
- 4-branch 2-adic root tree `roots`, exact address characterization `exact_address`
  (`t ∈ addr n k ↔ 2^k ∣ y^2`), and splitting theorem `tree_split`.
- Quadratic 2-adic inverse-square-root Newton step `newton_gain` over `ℤ`,
  2-adic sign classification `fibre_signs`, and `fibre_relation`.
- Exact reconciliation with Steinfeld-Zheng (2001): `lost_bit_reconciliation`
  (`2*m^2 ∣ a - t`), unshifted center-squaring invariance `center_square_period_shift`
  by `m^2 / 2 = D^2 / 8` (1-bit global / 2-bit per-root density loss), and the
  parity-shifted congruence `parity_shifted_square` modulo `8*m^2 = 2*D^2`.
-/

namespace CacheBarriers

/-- Recursive 2-adic root lift for `(l + j)^2 ≡ n [MOD 2^k]`. -/
def roots (n l : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 =>
    ((roots n l k).flatMap fun j => [j, j + 2 ^ k]).filter
      (fun j => decide (((l + j) * (l + j)) % 2 ^ (k + 1) = n % 2 ^ (k + 1)))

theorem roots_iff (n l k j : ℕ) :
    j ∈ roots n l k ↔ j < 2 ^ k ∧ (l + j) * (l + j) ≡ n [MOD 2 ^ k] := by
  induction k generalizing j with
  | zero => simp [roots, Nat.ModEq]; intro; omega
  | succ k ih =>
    rw [roots, List.mem_filter, decide_eq_true_eq, List.mem_flatMap]
    constructor
    · rintro ⟨⟨x, h, hx⟩, eq⟩
      have he := (ih x).mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact ⟨by rw [pow_succ]; omega, eq⟩
    · rintro ⟨u, h⟩
      refine ⟨?_, h⟩
      have h' : (l + j) * (l + j) ≡ n [MOD 2 ^ k] :=
        h.of_dvd (by rw [pow_succ]; exact dvd_mul_right _ _)
      rw [pow_succ] at u
      by_cases v : j < 2 ^ k
      · exact ⟨j, (ih _).mpr ⟨v, h'⟩, by simp⟩
      · have e : j - 2 ^ k ≡ j [MOD 2 ^ k] := by
          rw [Nat.modEq_iff_dvd' (by omega), show j - (j - 2 ^ k) = 2 ^ k by omega]
        have f := e.add_left l
        exact ⟨j - 2 ^ k, (ih _).mpr ⟨by omega, (f.mul f).trans h'⟩, by simp; omega⟩

theorem window_width (n l t m : ℕ) (hm : 0 < m) (base : n ≤ l * l) (large : n ≤ 256 * (m * m))
    (lo : l ≤ t) (hi : 8 * (t * t) ≤ 9 * n) : t - l < m := by
  by_contra! h
  have h1 : (l + m) * (l + m) ≤ t * t := Nat.mul_self_le_mul_self (by omega)
  by_cases sl : l ≤ 16 * m
  · have h2 := Nat.mul_le_mul_right l sl
    have h3 := Nat.mul_le_mul_right m sl
    have hp : 0 < m * m := Nat.mul_pos hm hm
    nlinarith only [base, h1, h2, h3, hp, hi]
  · have h2 : (17 * m) * (17 * m) ≤ t * t := Nat.mul_self_le_mul_self (by omega)
    have hp : 0 < m * m := Nat.mul_pos hm hm
    nlinarith only [h2, hp, large, hi]

def addr (n k : ℕ) : List ℕ :=
  let l := (n - 1).sqrt + 1
  ((roots n l k).map (fun j => l + j)).filter (fun t => decide (8 * (t * t) ≤ 9 * n))

theorem exact_address (n k t y : ℕ) (ne : 0 < n) (large : n ≤ 256 * (2 ^ k * 2 ^ k))
    (eq : t * t = n + y * y) (hi : 8 * (t * t) ≤ 9 * n) :
    t ∈ addr n k ↔ 2 ^ k ∣ y * y := by
  let l := (n - 1).sqrt + 1
  have lo : l ≤ t := Nat.sqrt_lt.mpr (by omega)
  have base : n ≤ l * l := by
    have h : n - 1 < l * l := Nat.lt_succ_sqrt _
    omega
  have mem : t - l ∈ roots n l k ↔ 2 ^ k ∣ y * y := by
    rw [roots_iff, Nat.add_sub_of_le lo, and_iff_right
        (window_width n l t _ (Nat.pow_pos (by decide)) base large lo hi), eq]
    constructor
    · intro h
      have m := (Nat.modEq_iff_dvd' (show n ≤ n + y * y by omega)).mp h.symm
      simpa using m
    · intro h
      exact ((Nat.modEq_iff_dvd' (show n ≤ n + y * y by omega)).mpr (by simpa using h)).symm
  change t ∈ ((roots n l k).map (fun j => l + j)).filter _ ↔ _
  rw [List.mem_filter, decide_eq_true_eq, and_iff_left hi, List.mem_map, ← mem]
  constructor
  · rintro ⟨j, h, e⟩
    rwa [show t - l = j by omega]
  · exact fun h => ⟨_, h, Nat.add_sub_of_le lo⟩

def decodeCenter (n t : ℕ) : ℕ := t - (t * t - n).sqrt
def treeFast (n k : ℕ) : ℕ := selectDivisor n ((addr n k).map (decodeCenter n))

theorem tree_split (p y k : ℕ) (hp : 1 < p) (shape : p + 2 * y ≤ 2 * p)
    (scale : p * (p + 2 * y) ≤ 256 * (2 ^ k * 2 ^ k)) (tail : 2 ^ k ∣ y * y) :
    let n := p * (p + 2 * y)
    1 < treeFast n k ∧ treeFast n k < n ∧ treeFast n k ∣ n := by
  let n := p * (p + 2 * y)
  let t := p + y
  have eq : t * t = n + y * y := by unfold t n; ring
  have hi : 8 * (t * t) ≤ 9 * n := by
    have a := Nat.mul_le_mul_left p (show 2 * y ≤ p by omega)
    have b := Nat.mul_le_mul_left y (show 2 * y ≤ p by omega)
    unfold t n; nlinarith only [a, b]
  have ge : p < n := by
    have h := Nat.mul_lt_mul_of_pos_left (show 1 < p + 2 * y by omega) (show 0 < p by omega)
    simpa [n] using h
  have mem := (exact_address n k t y (by omega) scale eq hi).mpr tail
  have dec : decodeCenter n t = p := by
    unfold decodeCenter
    rw [show t * t - n = y * y by omega, Nat.sqrt_eq]
    unfold t; omega
  exact select_picks n p _ (List.mem_map.mpr ⟨t, mem, dec⟩) ⟨hp, ge, dvd_mul_right _ _⟩

/-! ### 2-adic fibre signs and quadratic Newton lift -/

theorem cancel_two (k x z : ℕ) (a : x % 4 = 2) (d : 2 ^ (k + 1) ∣ x * z) :
    2 ^ k ∣ z := by
  have e : x = 2 * (x / 2) := by omega
  have oddx : Odd (x / 2) := ⟨x / 4, by omega⟩
  rw [e, Nat.mul_assoc, pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at d
  exact ((Nat.coprime_two_left.mpr oddx).pow_left k).dvd_of_dvd_mul_left d

theorem fibre_signs_aux (k x y : ℕ) (h : x ≤ y) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (sq : x * x ≡ y * y [MOD 2 ^ (k + 1)]) :
    x ≡ y [MOD 2 ^ k] ∨ 2 ^ k ∣ x + y := by
  have e : (y - x) * (x + y) = y * y - x * x := by
    have a : (y - x) * (x + y) + x * x = y * y := by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]; ring
    omega
  have d : 2 ^ (k + 1) ∣ (y - x) * (x + y) := by
    rw [e]; exact (Nat.modEq_iff_dvd' (Nat.mul_self_le_mul_self h)).mp sq
  by_cases t : (y - x) % 4 = 2
  · exact Or.inr (cancel_two _ _ _ t d)
  · rw [Nat.mul_comm] at d
    exact Or.inl ((Nat.modEq_iff_dvd' h).mpr (cancel_two _ _ _ (by omega) d))

theorem fibre_signs (k x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (sq : x * x ≡ y * y [MOD 2 ^ (k + 1)]) :
    x ≡ y [MOD 2 ^ k] ∨ 2 ^ k ∣ x + y := by
  rcases le_total x y with h | h
  · exact fibre_signs_aux _ _ _ h hx hy sq
  · rcases fibre_signs_aux _ _ _ h hy hx sq.symm with a | b
    · exact Or.inl a.symm
    · exact Or.inr (by rwa [Nat.add_comm])

theorem fibre_relation (k p q r s u v : ℕ) (hp : p % 2 = 1) (hr : r % 2 = 1) (hu : Odd u)
    (same : p * q ≡ r * s [MOD 2 ^ (k + 1)])
    (a : u * p ≡ v * q [MOD 2 ^ (k + 1)]) (b : u * r ≡ v * s [MOD 2 ^ (k + 1)]) :
    p ≡ r [MOD 2 ^ k] ∨ 2 ^ k ∣ p + r := by
  have e : u * (p * p) ≡ u * (r * r) [MOD 2 ^ (k + 1)] := calc
    _ = u * p * p := by ring
    _ ≡ v * q * p [MOD 2 ^ (k + 1)] := a.mul_right _
    _ = v * (p * q) := by ring
    _ ≡ v * (r * s) [MOD 2 ^ (k + 1)] := same.mul_left _
    _ = v * s * r := by ring
    _ ≡ u * r * r [MOD 2 ^ (k + 1)] := b.symm.mul_right _
    _ = u * (r * r) := by ring
  exact fibre_signs _ _ _ hp hr (e.cancel_left_of_coprime
    ((Nat.coprime_two_left.mpr hu).pow_left _).gcd_eq_one)

theorem newton_step (n x : ℤ) :
    4 - n * (x * (3 - n * x * x)) ^ 2 = (1 - n * x * x) ^ 2 * (4 - n * x * x) := by ring

theorem newton_gain (n x z h m : ℤ) (e : 1 - n * x * x = 2 * m * h)
    (update : 2 * z = x * (3 - n * x * x)) : m ^ 2 ∣ 1 - n * z * z := by
  refine ⟨h ^ 2 * (4 - n * x * x), ?_⟩
  have t := newton_step n x
  rw [← update, e] at t
  nlinarith only [t]

theorem curvature (t a h v n : ℤ) :
    ((t + 2 * h) ^ 2 - 4 * (a + 2 * v) * n) - 2 * ((t + h) ^ 2 - 4 * (a + v) * n) +
      (t ^ 2 - 4 * a * n) = 2 * h ^ 2 := by ring

theorem screen_mod (m n a t y : ℕ) (hm : 0 < m) (sq : y * y + 4 * a * n = t * t) :
    ∃ r < m, r * r + 4 * a * n ≡ t * t [MOD m] := by
  have e : y % m ≡ y [MOD m] := Nat.mod_mod _ _
  exact ⟨_, Nat.mod_lt _ hm, by rw [← sq]; exact (e.mul e).add_right _⟩

theorem mix_fermat (p q x y : ℕ)
    (xp : x ^ p ≡ x [MOD p]) (yp : y ^ p ≡ y [MOD p]) :
    x ^ p * y ^ q + y ^ p * x ^ q ≡ x * y ^ (p * q) + y * x ^ (p * q) [MOD p] := by
  rw [pow_mul y p q, pow_mul x p q]
  exact (xp.mul (yp.pow q).symm).add (yp.mul (xp.pow q).symm)

/-! ### Steinfeld-Zheng reconciliation and exact lost-bit theorems -/

/-- With `D = 2*m`, Steinfeld-Zheng's sum lift `2*a = r + r_inv * N` fixes the center `t`
    modulo `2*m^2 = D^2 / 2`. -/
theorem lost_bit_reconciliation (r r_inv m h k i a t : ℤ)
    (inv : r_inv * r = 1 + (2 * m) ^ 2 * i)
    (center : 2 * t = (r + 2 * m * h) + (r + 2 * m * k))
    (lift : 2 * a = r + r_inv * (r + 2 * m * h) * (r + 2 * m * k)) :
    2 * m ^ 2 ∣ a - t := by
  refine ⟨i * (2 * t - r) + r_inv * h * k, ?_⟩
  have id : 2 * a - 2 * t = (r_inv * r - 1) * (2 * t - r) + r_inv * (2 * m) ^ 2 * h * k := by
    rw [lift, center]; ring
  rw [inv] at id
  nlinarith only [id]

/-- Unshifted center squaring yields `t^2 ≡ N [MOD m^2]` (`m^2 = D^2 / 4`). -/
theorem center_square_mod (r m h k t : ℤ)
    (center : 2 * t = (r + 2 * m * h) + (r + 2 * m * k)) :
    m ^ 2 ∣ t ^ 2 - (r + 2 * m * h) * (r + 2 * m * k) := by
  refine ⟨(k - h) ^ 2, ?_⟩
  have ht : t = r + m * (h + k) := by linarith
  rw [ht]; ring

/-- Whenever `2 ∣ m` (i.e. `D = 2^α, α ≥ 2`), the congruence `t^2 ≡ N [MOD m^2]` is invariant
    under shifting `t` by `m^2 / 2 = D^2 / 8`: unshifted squaring therefore admits 8 classes
    modulo `D^2 / 2` globally (1-bit loss vs. Steinfeld-Zheng's 4 classes) and 4 sign-filtered
    classes per fixed root `r` (2-bit loss vs. Steinfeld-Zheng's unique class). -/
theorem center_square_period_shift (n t m : ℤ) (hm : 2 ∣ m) (sq : m ^ 2 ∣ t ^ 2 - n) :
    m ^ 2 ∣ (t + m ^ 2 / 2) ^ 2 - n := by
  obtain ⟨u, rfl⟩ := hm
  obtain ⟨q, hq⟩ := sq
  have hdiv : (2 * u) ^ 2 / 2 = 2 * u ^ 2 := by
    have : (2 * u) ^ 2 = 2 * (2 * u ^ 2) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hdiv]
  refine ⟨q + t + u ^ 2, ?_⟩
  linarith [hq]

/-- When `r mod D` is known and `k - h` is odd (publicly readable from `(N - r^2) / D mod 2`),
    the parity-shifted squaring equation holds modulo `8 * m^2 = 2 * D^2`. -/
theorem parity_shifted_square (r m h k t : ℤ)
    (center : 2 * t = (r + 2 * m * h) + (r + 2 * m * k))
    (hodd : ∃ w : ℤ, k - h = 2 * w + 1) :
    8 * m ^ 2 ∣ t ^ 2 - (r + 2 * m * h) * (r + 2 * m * k) - m ^ 2 := by
  obtain ⟨w, hw⟩ := hodd
  have ht : t = r + m * (h + k) := by linarith
  have heven : ∃ z : ℤ, w * (w + 1) = 2 * z := by
    rcases Int.even_or_odd w with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨c * (c + c + 1), by ring⟩
    · exact ⟨(2 * c + 1) * (c + 1), by ring⟩
  obtain ⟨z, hz⟩ := heven
  refine ⟨z, ?_⟩
  have hid : t ^ 2 - (r + 2 * m * h) * (r + 2 * m * k) - m ^ 2 =
      m ^ 2 * ((k - h) ^ 2 - 1) := by rw [ht]; ring
  rw [hid, hw]
  nlinarith only [hz]

theorem reduced_layers (n t m s e : ℤ) (base : t ^ 2 - n = m ^ 2 * e) :
    (t + s * m ^ 2) ^ 2 - n = m ^ 2 * (e + 2 * t * s + m ^ 2 * s ^ 2) := by
  nlinarith only [base]

theorem layer_period (e t m s : ℤ) :
    (24 : ℤ) ∣ (e + 2 * t * (s + 12) + m ^ 2 * (s + 12) ^ 2) -
      (e + 2 * t * s + m ^ 2 * s ^ 2) :=
  ⟨t + m ^ 2 * (s + 6), by ring⟩

theorem primitive_sq_mod (y : ℤ) (h : y % 2 ≠ 0) (g : y % 3 ≠ 0) : 24 ∣ y ^ 2 - 1 := by
  have z : y = 6 * (y / 6) + 1 ∨ y = 6 * (y / 6) + 5 := by omega
  generalize y / 6 = w at z
  have p : ∃ k : ℤ, w * w = w + 2 * k := by
    have f : w = 2 * (w / 2) ∨ w = 2 * (w / 2) + 1 := by omega
    generalize w / 2 = u at f
    rcases f with e | e
    · exact ⟨2 * u ^ 2 - u, by rw [e]; ring⟩
    · exact ⟨2 * u ^ 2 + u, by rw [e]; ring⟩
  obtain ⟨k, hk⟩ := p
  rcases z with e | e
  · exact ⟨2 * w + 3 * k, by rw [e]; nlinarith only [hk]⟩
  · exact ⟨4 * w + 3 * k + 1, by rw [e]; nlinarith only [hk]⟩

end CacheBarriers
