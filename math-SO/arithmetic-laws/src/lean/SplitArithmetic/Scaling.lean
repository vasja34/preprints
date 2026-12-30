import SplitArithmetic.Equivalence

/-! Rational supply expressed by clearing a common nonzero denominator.
This test of invariance uses a shear which even fixes the chosen unit. -/
namespace SplitArithmetic

def scaled (m d : ℤ) :=
  ∃ k : ℤ, 0 < k ∧ ∃ T, permitted m T ∧ compose T T = scalar (-(k^2*d))

def rationalCombination (T S : Op) :=
  ∃ k r s : ℤ, k ≠ 0 ∧ mix S 0 k = mix T r s

theorem rational_test {m d : ℤ} (g : 0 ≤ m) (h : 0 < d) : scaled m d ↔ 0 < m := by
  constructor
  · rintro ⟨k,w,T,a,b⟩
    have r := (negative_square_iff _ (by positivity : 0 < k^2*d)).mp b
    by_contra! u
    obtain rfl := le_antisymm u g
    exact zero_obstruction (t := 0) (n := k^2*d) (by rw [zero_pow (by decide), sub_zero]; positivity)
      ⟨T, a, r⟩
  intro u
  refine ⟨m,u,⟨0,-m*d,m,0⟩,dvd_refl _,?_⟩
  apply op_ext <;> simp [compose,scalar] <;> ring

theorem rational_supply {m : ℤ} (p : 0 < m) (T : Op) :
    ∃ k : ℤ, 0 < k ∧ permitted m (mix T 0 k) :=
  ⟨m,p,dvd_mul_right m _⟩

theorem line_at_zero {T : Op} (h : permitted 0 T) :
    ∀ x : ℤ, (act T (x,0)).2 = 0 := by
  have c : T.c = 0 := zero_dvd_iff.mp h
  intro x
  simp [act,c]

theorem shear_moves {T : Op} {m : ℤ} (p : 0 < m) (b : T.b ≠ 0) :
    let U := compose (compose (shear 1 m) T) (shear 1 (-m))
    conjugate m T U ∧ ¬rationalCombination T U := by
  let U := compose (compose (shear 1 m) T) (shear 1 (-m))
  have g : Change m (shear 1 m) (shear 1 (-m)) := by
    simpa using matrix_shear (s := 1) (by decide) (dvd_refl m)
  refine ⟨⟨_,_,g,conjugate_form g T⟩, ?_⟩
  rintro ⟨k,r,s,n,e⟩
  have y : k*U.b = s*T.b := congrArg Op.b e
  have x : 0+k*U.a = r+s*T.a := congrArg Op.a e
  have z : 0+k*U.d = r+s*T.d := congrArg Op.d e
  have u : U.b = T.b := by simp [U,compose,shear]
  have v : U.a = T.a-m*T.b := by simp [U,compose,shear]; ring
  have w : U.d = T.d+m*T.b := by simp [U,compose,shear,add_comm]
  rw [u] at y
  obtain rfl := mul_right_cancel₀ b y
  rw [v] at x
  rw [w] at z
  have impossible : 2*k*m*T.b = 0 := by linear_combination z - x
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) n) p.ne') b) impossible

theorem noncanonical {T : Op} {m : ℤ} (p : 0 < m) (a : permitted m T)
    (h : 0 < delta T) :
    ∃ U, permitted m U ∧ conjugate m T U ∧ readings T = readings U ∧
      ¬rationalCombination T U := by
  have g := shear_moves p (nonzero_corners h).1
  exact ⟨_,conjugate_allowed g.1 a, g.1,(invariant g.1).1,g.2⟩

end SplitArithmetic
