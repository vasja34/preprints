import Std

/-!
An integral witness for one input in the four marked action rings.
The acting matrix may depend on the input. The level s constrains the action.
A separate positive integer m specifies the observation precision.
-/

namespace Splitting.Actions.Orbit

/-- Entries in row order. Matrices act on coordinate columns. -/
structure Matrix where
  xx : Int
  xy : Int
  yx : Int
  yy : Int

def act (T : Matrix) (x y : Int) : Int × Int :=
  (T.xx * x + T.xy * y, T.yx * x + T.yy * y)

def mul (T U : Matrix) : Matrix :=
  ⟨T.xx * U.xx + T.xy * U.yx, T.xx * U.xy + T.xy * U.yy,
   T.yx * U.xx + T.yy * U.yx, T.yx * U.xy + T.yy * U.yy⟩

def add (T U : Matrix) : Matrix :=
  ⟨T.xx + U.xx, T.xy + U.xy, T.yx + U.yx, T.yy + U.yy⟩

def scale (s : Int) (T : Matrix) : Matrix :=
  ⟨s * T.xx, s * T.xy, s * T.yx, s * T.yy⟩

def I : Matrix := ⟨1, 0, 0, 1⟩
def N : Matrix := ⟨0, -1, 1, 3⟩

/-- The prescribed integral expression a I + b N + s V. -/
def mix (s a b : Int) (V : Matrix) : Matrix :=
  add (add (scale a I) (scale b N)) (scale s V)

def Congruent (s : Int) (T U : Matrix) : Prop :=
  s ∣ T.xx - U.xx ∧ s ∣ T.xy - U.xy ∧
  s ∣ T.yx - U.yx ∧ s ∣ T.yy - U.yy

/-- Commutation is imposed on the two class coordinates. -/
def Allowed (s : Int) (T : Matrix) : Prop :=
  Congruent s (mul T N) (mul N T)

theorem commutation_test (s : Int) (T : Matrix) :
    Allowed s T ↔ s ∣ T.xy + T.yx ∧ s ∣ T.yy - T.xx - 3 * T.yx := by
  dsimp [Allowed, Congruent, mul, N]
  constructor
  · rintro ⟨⟨r, hr⟩, _, ⟨t, ht⟩, _⟩
    exact ⟨⟨r, by grind⟩, ⟨t, by grind⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨t, ht⟩⟩
    exact ⟨⟨r, by grind⟩, ⟨t + 3 * r, by grind⟩, ⟨t, by grind⟩, ⟨-r, by grind⟩⟩

theorem allowed_form (s : Int) (T : Matrix) :
    Allowed s T ↔ ∃ a b : Int, ∃ V : Matrix, T = mix s a b V := by
  rw [commutation_test]
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨t, ht⟩⟩
    refine ⟨T.yy - 3 * T.yx, T.yx, ⟨-t, r, 0, 0⟩, ?_⟩
    cases T
    dsimp [mix, add, scale, I, N] at *
    grind
  · rintro ⟨a, b, V, rfl⟩
    dsimp [mix, add, scale, I, N]
    exact ⟨⟨V.xy + V.yx, by grind⟩, ⟨V.yy - V.xx - 3 * V.yx, by grind⟩⟩

theorem act_scale (T : Matrix) (d x y : Int) :
    act T (d * x) (d * y) = (d * (act T x y).1, d * (act T x y).2) := by
  dsimp [act]
  grind

/-- Determinant of the two columns v and Nv. -/
def det (x y : Int) : Int := x * x + 3 * x * y + y * y

theorem residue_six :
    ∀ i j : Fin 6,
      ¬ ((i.val : Int) % 2 = 0 ∧ (j.val : Int) % 2 = 0) →
      ¬ ((i.val : Int) % 3 = 0 ∧ (j.val : Int) % 3 = 0) →
      det i.val j.val % 6 = 1 ∨ det i.val j.val % 6 = 5 := by
  decide

theorem det_reduce (x y : Int) :
    det x y % 6 = det (x % 6) (y % 6) % 6 := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  refine ⟨(x / 6) * (x + x % 6 + 3 * y) +
    (y / 6) * (3 * (x % 6) + y + y % 6), ?_⟩
  have hx : x % 6 = x - 6 * (x / 6) := by omega
  have hy : y % 6 = y - 6 * (y / 6) := by omega
  rw [hx, hy]
  unfold det
  grind

theorem primitive_det {x y : Int} (h : x.gcd y = 1) :
    det x y % 6 = 1 ∨ det x y % 6 = 5 := by
  let i : Fin 6 := ⟨(x % 6).toNat, by omega⟩
  let j : Fin 6 := ⟨(y % 6).toNat, by omega⟩
  have hi : (i.val : Int) = x % 6 := by
    exact Int.toNat_of_nonneg (by omega)
  have hj : (j.val : Int) = y % 6 := by
    exact Int.toNat_of_nonneg (by omega)
  have f := residue_six i j
  rw [hi, hj] at f
  rw [det_reduce]
  apply f
  · rintro ⟨hx, hy⟩
    have hx' : x % 2 = 0 := by omega
    have hy' : y % 2 = 0 := by omega
    have bad := Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hx') (Int.dvd_of_emod_eq_zero hy')
    rw [h] at bad
    omega
  · rintro ⟨hx, hy⟩
    have hx' : x % 3 = 0 := by omega
    have hy' : y % 3 = 0 := by omega
    have bad := Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hx') (Int.dvd_of_emod_eq_zero hy')
    rw [h] at bad
    omega

theorem primitive_unit {x y : Int} (h : x.gcd y = 1) :
    ∃ c k : Int, c * det x y + 6 * k = 1 := by
  rcases primitive_det h with r | r
  · exact ⟨1, -(det x y / 6), by omega⟩
  · exact ⟨-1, det x y / 6 + 1, by omega⟩

/-- The two entries of adj[v,Nv] w. -/
def first (x y : Int) (w : Int × Int) : Int :=
  (x + 3 * y) * w.1 + y * w.2

def second (x y : Int) (w : Int × Int) : Int :=
  x * w.2 - y * w.1

/-- Use kT as the correction matrix so the result is an exact equality. -/
theorem adjugate_action (T : Matrix) (x y c k : Int) :
    act (mix 6 (c * first x y (act T x y)) (c * second x y (act T x y)) (scale k T)) x y =
      ((c * det x y + 6 * k) * (act T x y).1, (c * det x y + 6 * k) * (act T x y).2) := by
  dsimp [first, second, det, act, mix, add, scale, I, N]
  grind

theorem primitive_orbit (T : Matrix) {x y : Int} (h : x.gcd y = 1) :
    ∃ a b : Int, ∃ V : Matrix, act (mix 6 a b V) x y = act T x y := by
  obtain ⟨c, k, hk⟩ := primitive_unit h
  have exactAction := adjugate_action T x y c k
  rw [hk, Int.one_mul, Int.one_mul] at exactAction
  exact ⟨_, _, _, exactAction⟩

/-- The same integral matrix must return both signed coordinates on this one input. -/
theorem orbit_six (T : Matrix) (x y : Int) :
    ∃ a b : Int, ∃ V : Matrix, act (mix 6 a b V) x y = act T x y := by
  by_cases zero : x = 0 ∧ y = 0
  · rcases zero with ⟨rfl, rfl⟩
    exact ⟨0, 0, T, by simp [act]⟩
  let d : Int := x.gcd y
  have cop : (x / d).gcd (y / d) = 1 := by
    by_cases hx : x = 0
    · exact Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right (by omega)
    · exact Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left hx
  obtain ⟨a, b, V, he⟩ := primitive_orbit T cop
  have hx : d * (x / d) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)
  have hy : d * (y / d) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)
  have hs : act (mix 6 a b V) (d * (x / d)) (d * (y / d)) =
      act T (d * (x / d)) (d * (y / d)) := by
    rw [act_scale, act_scale T, he]
  rw [hx, hy] at hs
  exact ⟨a, b, V, hs⟩

theorem orbit_divisor {s : Int} (hs : s ∣ 6) (T : Matrix) (x y : Int) :
    ∃ U : Matrix, Allowed s U ∧ act U x y = act T x y := by
  obtain ⟨a, b, V, he⟩ := orbit_six T x y
  have h6 : Allowed 6 (mix 6 a b V) := (allowed_form _ _).mpr ⟨a, b, V, rfl⟩
  obtain ⟨u, v⟩ := (commutation_test _ _).mp h6
  exact ⟨_, (commutation_test _ _).mpr ⟨Int.dvd_trans hs u, Int.dvd_trans hs v⟩, he⟩

/-- An output is attainable at the specified single input. -/
def Reaches (s x y : Int) (w : Int × Int) : Prop :=
  ∃ U : Matrix, Allowed s U ∧ act U x y = w

theorem same_orbit {s t : Int} (hs : s ∣ 6) (ht : t ∣ 6) (x y : Int) (w : Int × Int) :
    Reaches s x y w ↔ Reaches t x y w := by
  constructor
  · rintro ⟨T, _, rfl⟩
    exact orbit_divisor ht T x y
  · rintro ⟨T, _, rfl⟩
    exact orbit_divisor hs T x y

/-- Stability is tested on an arbitrary subset of the integral plane. -/
def Stable (s : Int) (A : Int × Int → Prop) : Prop :=
  ∀ T : Matrix, Allowed s T → ∀ x y : Int, A (x, y) → A (act T x y)

def StableAll (A : Int × Int → Prop) : Prop :=
  ∀ T : Matrix, ∀ x y : Int, A (x, y) → A (act T x y)

theorem stable_iff_all {s : Int} (hs : s ∣ 6) (A : Int × Int → Prop) :
    Stable s A ↔ StableAll A := by
  constructor
  · intro stable T x y ha
    obtain ⟨U, hu, he⟩ := orbit_divisor hs T x y
    rw [← he]
    exact stable U hu x y ha
  · exact fun stable T _ => stable T

theorem same_stable {s t : Int} (hs : s ∣ 6) (ht : t ∣ 6) (A : Int × Int → Prop) :
    Stable s A ↔ Stable t A :=
  (stable_iff_all hs A).trans (stable_iff_all ht A).symm

/-- Coordinates after reduction to any positive precision. -/
def residue (m : Nat) (hm : 0 < m) (z : Int) : Fin m :=
  ⟨(z % (m : Int)).toNat, by
    have bound := Int.emod_lt_of_pos z (show (0 : Int) < m by omega)
    omega⟩

def actAt (m : Nat) (hm : 0 < m) (T : Matrix) (v : Fin m × Fin m) : Fin m × Fin m :=
  let w := act T v.1.val v.2.val
  (residue m hm w.1, residue m hm w.2)

/-- Reduce the integral actions selected by commutation modulo s. -/
def StableAt (s : Int) (m : Nat) (hm : 0 < m) (A : Fin m × Fin m → Prop) : Prop :=
  ∀ T : Matrix, Allowed s T → ∀ v : Fin m × Fin m, A v → A (actAt m hm T v)

theorem same_stable_at {s t : Int} (hs : s ∣ 6) (ht : t ∣ 6)
    (m : Nat) (hm : 0 < m) (A : Fin m × Fin m → Prop) :
    StableAt s m hm A ↔ StableAt t m hm A := by
  have transfer : ∀ {p q : Int}, p ∣ 6 → StableAt p m hm A → StableAt q m hm A := by
    intro p q hp stable T _ v ha
    obtain ⟨U, hu, he⟩ := orbit_divisor hp T v.1.val v.2.val
    have eq : actAt m hm U v = actAt m hm T v := by
      unfold actAt
      rw [he]
    rw [← eq]
    exact stable U hu v ha
  exact ⟨transfer hs, transfer ht⟩

end Splitting.Actions.Orbit
