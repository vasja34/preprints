import SplitArithmetic.Spectrum

/-! No positive D survives at level D squared. This also treats
finite lists of negative answers at level zero. -/
namespace SplitArithmetic

theorem square_factor {a b x : ℤ} (ha : 0 ≤ a) (h : IsCoprime a b) (s : a*b = x^2) :
    ∃ y : ℤ, a = y^2 := by
  have g : IsUnit (gcd a.natAbs b.natAbs) := by
    change IsUnit (Nat.gcd _ _)
    rw [(Int.isCoprime_iff_nat_coprime.mp h).gcd_eq_one]
    exact isUnit_one
  have r : a.natAbs*b.natAbs = x.natAbs^2 := by
    rw [← Int.natAbs_mul,s,Int.natAbs_pow]
  obtain ⟨y,h⟩ := exists_eq_pow_of_mul_eq_pow g r
  exact ⟨y,by rw [← Nat.cast_pow,← h,Int.natCast_natAbs,abs_of_nonneg ha]⟩

theorem excludes_square {D : ℕ} (h : 0 < D) : ¬occurs (↑(D^2 : ℕ)) D := by
  rw [discriminant_test,Nat.cast_pow]
  rintro ⟨x,a,r⟩
  have t : 0 < (D:ℤ) := by omega
  have s : (4*(D:ℤ)*a-1)*D=x^2 := by linear_combination -r
  have b : 0 ≤ 4*(D:ℤ)*a-1 := nonneg_of_mul_nonneg_left (s.symm ▸ sq_nonneg x) t
  have g : IsCoprime (4*(D:ℤ)*a-1) D := ⟨-1,4*a,by ring⟩
  obtain ⟨y,w⟩ := square_factor b g s
  rw [mul_assoc] at w
  have := mod_four y
  omega

end SplitArithmetic
