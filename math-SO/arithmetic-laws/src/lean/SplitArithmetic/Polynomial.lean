import SplitArithmetic.Operators

/-! We use the positive number Δ, so the order discriminant is −Δ. -/
namespace SplitArithmetic

def poly (t n x : ℤ) := x^2-t*x+n

def request (t n : ℤ) (T : Op) := trace T = t ∧ det T = n

theorem cayley (T : Op) : compose T T = mix T (-det T) (trace T) := by
  apply op_ext <;> simp only [compose, mix, det, trace] <;> ring

theorem polynomial (T : Op) : poly (trace T) (det T) T.a = -T.b*T.c := by
  simp only [trace, det, poly]
  ring

theorem square_identity (t n x : ℤ) :
    4 * poly t n x = (2*x-t)^2 + (4*n - t^2) := by
  unfold poly
  ring

theorem spread (T : Op) : delta T = -4*T.b*T.c-(T.d-T.a)^2 := by
  simp only [delta, trace, det]
  ring

theorem negative_product {T : Op} (h : 0 < delta T) : T.b*T.c < 0 := by
  rw [spread] at h
  nlinarith [sq_nonneg (T.d-T.a)]

theorem nonzero_corners {T : Op} (h : 0 < delta T) : T.b ≠ 0 ∧ T.c ≠ 0 :=
  mul_ne_zero_iff.mp (negative_product h).ne

theorem positive_residual {t n : ℤ} (h : 0 < 4*n-t^2) (x : ℤ) :
    0 < poly t n x := by
  nlinarith [square_identity t n x, sq_nonneg (2*x-t)]

theorem negative_square_iff (T : Op) {d : ℤ} (hd : 0 < d) :
    compose T T = scalar (-d) ↔ request 0 d T := by
  rw [cayley]
  constructor
  · intro g
    have ha : -det T + trace T * T.a = -d := congrArg Op.a g
    have hb : trace T * T.b = 0 := congrArg Op.b g
    have n : T.b ≠ 0 := by
      intro h
      simp only [det, trace, h] at ha
      nlinarith [sq_nonneg T.a]
    have a := (mul_eq_zero.mp hb).resolve_right n
    rw [a, zero_mul, add_zero] at ha
    exact ⟨a, neg_inj.mp ha⟩
  rintro ⟨a,b⟩
  rw [a,b]
  simp [mix, scalar]

theorem trace_norm_unique {S T : Op} (h : S.b ≠ 0) (b : S.b = T.b) (d : S.d = T.d)
    (tr : trace S = trace T) (n : det S = det T) : S = T := by
  have a : S.a = T.a := by unfold trace at tr; omega
  have c : S.c = T.c := by
    apply mul_left_cancel₀ h
    unfold det at n
    rw [a, d, ← b] at n
    exact sub_right_inj.mp n
  exact op_ext a b c d

theorem combination (T : Op) (r s u v : ℤ) :
    compose (mix T r s) (mix T u v) =
      mix T (r*u-det T*s*v) (r*v+s*u+trace T*s*v) := by
  apply op_ext <;> simp only [compose, mix, det, trace] <;> ring

theorem sum_mix (T : Op) (r s u v : ℤ) (x : Plane) :
    act (mix T r s) x + act (mix T u v) x = act (mix T (r+u) (s+v)) x := by
  simp only [act_mix, add_smul]
  abel

theorem coefficients {T : Op} (h : T.b ≠ 0) (r s u v : ℤ) :
    mix T r s = mix T u v ↔ r = u ∧ s = v := by
  constructor
  · intro e
    have a : r+s*T.a = u+v*T.a := congrArg Op.a e
    have b : s*T.b = v*T.b := congrArg Op.b e
    have eq := mul_right_cancel₀ h b
    rw [eq] at a
    exact ⟨add_right_cancel a, eq⟩
  rintro ⟨rfl,rfl⟩
  rfl

end SplitArithmetic
