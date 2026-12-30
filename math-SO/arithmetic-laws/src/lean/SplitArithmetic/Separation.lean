import SplitArithmetic.Tests

/-! Multiplying a discriminant and a level by the same prime square
does not affect membership. The obstruction then needs only two steps. -/
namespace SplitArithmetic

theorem strip_square {p : ℕ} (hp : p.Prime) (n : ℕ) (D : ℤ) :
    occurs (↑(p^2*n : ℕ)) ((p:ℤ)^2*D) ↔ occurs n D := by
  rw [discriminant_test, discriminant_test, Nat.cast_mul,Nat.cast_pow]
  have eq (y : ℤ) : (4*((p:ℤ)^2*n) ∣ ((p:ℤ)*y)^2 + p^2*D) ↔
      (4*(n:ℤ) ∣ y^2+D) := by
    rw [mul_pow, ← mul_add, mul_left_comm 4,
      Int.mul_dvd_mul_iff_left (by have := hp.pos; positivity : (p:ℤ)^2 ≠ 0)]
  constructor
  · rintro ⟨x,h⟩
    have a : (p:ℤ)^2 ∣ x^2+(p:ℤ)^2*D :=
      dvd_trans (dvd_mul_of_dvd_right (dvd_mul_right _ _) 4) h
    have b : (p:ℤ)^2 ∣ x^2 := (dvd_add_left (dvd_mul_right _ _)).mp a
    have c := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
      (dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) b)
    obtain ⟨y,rfl⟩ := c
    exact ⟨y,(eq _).mp h⟩
  rintro ⟨y,h⟩
  exact ⟨p*y,(eq _).mpr h⟩

theorem missing_power {p : ℕ} (a : p.Prime) (j n : ℕ) (hn : 0 < n) (f : ¬p^j ∣ n) :
    ∃ D : ℤ, spectrum n D ∧ D ≤ 4*n*p ∧ ¬occurs (↑(p^j:ℕ)) D := by
  induction j using Nat.strong_induction_on generalizing n with
  | ind j ih =>
    by_cases d : p ∣ n
    · have k : 2 ≤ j := by
        by_contra! h
        rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp_all
      by_cases s : p^2 ∣ n
      · obtain ⟨u,rfl⟩ := s
        have r : j = 2+(j-2) := by omega
        have h : ¬ p^(j-2) ∣ u := fun x => f (by
          conv_lhs => rw [r,pow_add]
          exact mul_dvd_mul_left _ x)
        have hu : 0 < u := Nat.pos_of_mul_pos_left hn
        obtain ⟨D,⟨w,g⟩,y,z⟩ := ih (j-2) (by omega) u hu h
        have pp : 0 < (p:ℤ) := by exact_mod_cast a.pos
        refine ⟨(p:ℤ)^2*D,⟨by positivity,(strip_square a _ _).mpr g⟩,?_,?_⟩
        · rw [Nat.cast_mul,Nat.cast_pow]
          nlinarith only [mul_le_mul_of_nonneg_left y (sq_nonneg (p:ℤ))]
        intro g
        have e : p^j = p^2*p^(j-2) := by conv_lhs => rw [r,pow_add]
        rw [e, strip_square a] at g
        exact z g
      have pn : occurs n (4*n) := (trace_zero _ _).mpr ⟨0,by simp⟩
      have np : 1 ≤ (p:ℤ) := by exact_mod_cast a.pos
      exact ⟨4*n,⟨by omega,pn⟩,le_mul_of_one_le_right (by omega) np,
        fun e => second_missing a d s (inherited (Nat.pow_dvd_pow p k) e)⟩
    obtain ⟨D,g,h,q⟩ := first_missing hn a d
    have nj : j ≠ 0 := by rintro rfl; simp at f
    exact ⟨D,g,h,fun e => q (inherited (dvd_pow_self _ nj) e)⟩

end SplitArithmetic
