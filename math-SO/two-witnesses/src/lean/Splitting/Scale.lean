import Std

/-!
A formula in the language of actions. The variables are integral
matrices. The test uses the ambient family, zero, subtraction, composition
and equality. No choice of coordinates or modulus occurs in its syntax.
-/
namespace Splitting.Actions.Scale

/-- Entries in row order, acting on columns. -/
structure Matrix where
  xx : Int
  xy : Int
  yx : Int
  yy : Int

def zero : Matrix := ⟨0, 0, 0, 0⟩

def scalar (u : Int) : Matrix := ⟨u, 0, 0, u⟩

def scale (s : Int) (T : Matrix) : Matrix :=
  ⟨s * T.xx, s * T.xy, s * T.yx, s * T.yy⟩

def add (T U : Matrix) : Matrix :=
  ⟨T.xx + U.xx, T.xy + U.xy, T.yx + U.yx, T.yy + U.yy⟩

def sub (T U : Matrix) : Matrix :=
  ⟨T.xx - U.xx, T.xy - U.xy, T.yx - U.yx, T.yy - U.yy⟩

def mul (T U : Matrix) : Matrix :=
  ⟨T.xx * U.xx + T.xy * U.yx, T.xx * U.xy + T.xy * U.yy,
   T.yx * U.xx + T.yy * U.yx, T.yx * U.xy + T.yy * U.yy⟩

def bracket (P Q : Matrix) : Matrix := sub (mul P Q) (mul Q P)

def Witness (T P Q : Matrix) : Prop :=
  bracket P Q ≠ zero ∧ mul T P = mul P T ∧ mul T Q = mul Q T ∧
  mul T T = mul (bracket P Q) (bracket P Q)

/-- E restricts the two quantified actions. The free input is T. -/
def Test (E : Matrix → Prop) (T : Matrix) : Prop :=
  T = zero ∨ ∃ P Q : Matrix, E P ∧ E Q ∧ Witness T P Q

/-- Fix the first witness in advance for every nonzero input. -/
def FixedTest (E : Matrix → Prop) (P T : Matrix) : Prop :=
  T = zero ∨ ∃ Q : Matrix, E Q ∧ Witness T P Q

def normal (a b d : Int) : Matrix := ⟨a, b, 1, d⟩

def linear (N : Matrix) (r t : Int) : Matrix :=
  add (scalar r) (scale t N)

def mix (s : Int) (N : Matrix) (r t : Int) (V : Matrix) : Matrix :=
  add (linear N r t) (scale s V)

def Family (s : Int) (N T : Matrix) : Prop :=
  ∃ r t : Int, ∃ V : Matrix, T = mix s N r t V

inductive Axis where
  | diagonal
  | upper
  | lower

def coord (T : Matrix) : Axis → Int
  | .diagonal => T.xx - T.yy
  | .upper => T.xy
  | .lower => T.yx

def Aligned (T P : Matrix) : Prop :=
  ∀ i j : Axis, coord T i * coord P j = coord T j * coord P i

theorem commuting_iff (T P : Matrix) :
    mul T P = mul P T ↔ Aligned T P := by
  simp only [mul, Matrix.mk.injEq]
  constructor
  · intro h i j
    cases i <;> cases j <;> dsimp [coord] <;> grind
  · intro h
    have e := h .diagonal .upper
    have f := h .diagonal .lower
    have g := h .upper .lower
    dsimp [coord] at e f g
    grind

/-- A nonzero coordinate of the common triple can be cancelled over the integers. -/
theorem common_nonzero {T P Q : Matrix} (hp : Aligned T P) (hq : Aligned T Q)
    (i : Axis) (hi : coord T i ≠ 0) : Aligned P Q := by
  intro j k
  apply Int.eq_of_mul_eq_mul_left hi
  calc
    _ = (coord T i * coord P j) * coord Q k := by ac_rfl
    _ = (coord T j * coord P i) * coord Q k := by rw [hp i j]
    _ = (coord T j * coord Q k) * coord P i := by ac_rfl
    _ = (coord T k * coord Q j) * coord P i := by rw [hq j k]
    _ = (coord T k * coord P i) * coord Q j := by ac_rfl
    _ = (coord T i * coord P k) * coord Q j := by rw [hp k i]
    _ = _ := by ac_rfl

theorem bracket_zero {P Q : Matrix} (h : mul P Q = mul Q P) : bracket P Q = zero := by
  rw [bracket, h]
  simp [sub, zero]

theorem forced_scalar {T P Q : Matrix} (hk : bracket P Q ≠ zero)
    (hp : mul T P = mul P T) (hq : mul T Q = mul Q T) : T = scalar T.xx := by
  have vanish (i : Axis) : coord T i = 0 := by
    by_cases hi : coord T i = 0
    · exact hi
    · have h := common_nonzero ((commuting_iff _ _).mp hp) ((commuting_iff _ _).mp hq) i hi
      exact False.elim (hk (bracket_zero ((commuting_iff _ _).mpr h)))
  have e := vanish .diagonal
  have f := vanish .upper
  have g := vanish .lower
  cases T
  dsimp [coord, scalar] at e f g ⊢
  grind

/-- The two terms independent of s are linear polynomials in the same N. -/
theorem bracket_factor (s : Int) (N : Matrix) (r t i j : Int) (V W : Matrix) :
    bracket (mix s N r t V) (mix s N i j W) =
      scale s (add (bracket V (mix s N i j W)) (bracket (linear N r t) W)) := by
  simp only [bracket, mix, linear, add, sub, mul, scale, scalar, Matrix.mk.injEq]
  grind

theorem bracket_multiple {s : Int} {N P Q : Matrix} (hp : Family s N P)
    (hq : Family s N Q) : ∃ W : Matrix, bracket P Q = scale s W := by
  obtain ⟨r, t, V, rfl⟩ := hp
  obtain ⟨i, j, W, rfl⟩ := hq
  exact ⟨_, bracket_factor s N r t i j V W⟩

/-- The gcd identity for equal positive powers removes the square over the integers. -/
theorem square_divides {s u : Int} {W : Matrix}
    (h : mul (scalar u) (scalar u) = mul (scale s W) (scale s W)) : s ∣ u := by
  have diag := congrArg Matrix.xx h
  dsimp [mul, scalar, scale] at diag
  have hd : s ^ 2 ∣ u ^ 2 := ⟨W.xx * W.xx + W.xy * W.yx, by grind⟩
  exact (Int.pow_dvd_pow_iff (by decide : (2 : Nat) ≠ 0)).mp hd

/-- This direction does not require any entry of N to be a unit. -/
theorem test_necessary {s : Int} {N T : Matrix} (h : Test (Family s N) T) :
    ∃ u : Int, T = scalar u ∧ s ∣ u := by
  rcases h with h0 | ⟨P, Q, hp, hq, hk, htp, htq, hsquare⟩
  · exact ⟨0, h0, Int.dvd_zero s⟩
  · have ht := forced_scalar hk htp htq
    obtain ⟨W, hw⟩ := bracket_multiple hp hq
    refine ⟨T.xx, ht, square_divides (W := W) ?_⟩
    rw [← ht, ← hw]
    exact hsquare

def corner (u : Int) : Matrix := ⟨0, u, 0, 0⟩

theorem scalar_member (s u : Int) (N : Matrix) : Family s N (scalar u) := by
  refine ⟨u, 0, zero, ?_⟩
  simp [mix, linear, add, scalar, scale, zero]

theorem generator_member (s : Int) (N : Matrix) : Family s N N := by
  refine ⟨0, 1, zero, ?_⟩
  cases N
  simp [mix, linear, add, scalar, scale, zero]

theorem corner_member {s u : Int} (N : Matrix) (h : s ∣ u) : Family s N (corner u) := by
  obtain ⟨r, rfl⟩ := h
  refine ⟨0, 0, corner r, ?_⟩
  simp [mix, linear, add, scalar, scale, corner]

theorem corner_bracket (a b d u : Int) :
    bracket (normal a b d) (corner u) = ⟨-u, u * (a - d), 0, u⟩ := by
  simp only [bracket, normal, corner, sub, mul, Matrix.mk.injEq]
  grind

theorem scalar_commutes (u : Int) (P : Matrix) :
    mul (scalar u) P = mul P (scalar u) := by
  simp only [mul, scalar, Matrix.mk.injEq]
  grind

theorem corner_witness (a b d : Int) {u : Int} (hu : u ≠ 0) :
    Witness (scalar u) (normal a b d) (corner u) := by
  refine ⟨?_, scalar_commutes _ _, scalar_commutes _ _, ?_⟩
  · rw [corner_bracket]
    intro h
    exact hu (congrArg Matrix.yy h)
  · rw [corner_bracket]
    simp only [mul, scalar, Matrix.mk.injEq]
    grind

theorem fixed_to_test {E : Matrix → Prop} {P T : Matrix}
    (hp : E P) (h : FixedTest E P T) : Test E T := by
  rcases h with h0 | ⟨Q, hq, hw⟩
  · exact .inl h0
  · exact .inr ⟨P, Q, hp, hq, hw⟩

theorem fixed_sufficient (a b d : Int) {s u : Int} (hu : s ∣ u) :
    FixedTest (Family s (normal a b d)) (normal a b d) (scalar u) := by
  by_cases hz : u = 0
  · subst u
    exact .inl rfl
  · exact .inr ⟨corner u, corner_member _ hu, corner_witness a b d hz⟩

/-- The quantified test actually forces membership even for an arbitrary input T. -/
theorem scale_test_iff (s a b d : Int) (T : Matrix) :
    Test (Family s (normal a b d)) T ↔ ∃ u : Int, T = scalar u ∧ s ∣ u := by
  refine ⟨test_necessary, ?_⟩
  rintro ⟨u, rfl, hu⟩
  exact fixed_to_test (generator_member _ _) (fixed_sufficient a b d hu)

/-- Restrict the free variable itself to the ambient family. -/
theorem internal_test_iff (s a b d : Int) (T : Matrix) :
    let E := Family s (normal a b d)
    E T ∧ Test E T ↔ ∃ u : Int, T = scalar u ∧ s ∣ u := by
  dsimp only
  rw [scale_test_iff]
  constructor
  · exact And.right
  · rintro ⟨u, rfl, hu⟩
    exact ⟨scalar_member _ _ _, u, rfl, hu⟩

/-- One P works for all inputs. The second witness is allowed to depend on T. -/
theorem uniform_first (s a b d : Int) :
    let N := normal a b d
    let E := Family s N
    E N ∧ ∀ T : Matrix, Test E T ↔ FixedTest E N T := by
  refine ⟨generator_member _ _, fun T => ⟨?_, fixed_to_test (generator_member _ _)⟩⟩
  intro h
  obtain ⟨u, rfl, hu⟩ := test_necessary h
  exact fixed_sufficient a b d hu

/-- For a positive scale both a nonzero successful action and a failing action occur. -/
theorem positive_instance {s : Int} (hs : 0 < s) (a b d : Int) :
    let N := normal a b d
    let E := Family s N
    E (scalar s) ∧ scalar s ≠ zero ∧ Test E (scalar s) ∧ E N ∧ ¬ Test E N := by
  refine ⟨scalar_member _ _ _, ?_, (scale_test_iff _ _ _ _ _).mpr ⟨s, rfl, Int.dvd_refl s⟩,
    generator_member _ _, ?_⟩
  · intro hz
    have bad : s = 0 := congrArg Matrix.xx hz
    omega
  · intro h
    obtain ⟨u, hu, _⟩ := test_necessary h
    have bad : (1 : Int) = 0 := congrArg Matrix.yx hu
    omega

end Splitting.Actions.Scale
