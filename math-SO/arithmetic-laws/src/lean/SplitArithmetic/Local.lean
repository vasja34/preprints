import SplitArithmetic.Scaling
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Finite tests for integral quarter turns, including the ramified
prime. The prime-field criterion is the Mathlib theorem cited below. -/
namespace SplitArithmetic

def root (n : ℕ) (d : ℤ) := ∃ x : ℤ, (n:ℤ) ∣ x^2+d

theorem roots_down {m n : ℕ} {d : ℤ} (a : m ∣ n) (h : root n d) : root m d := by
  obtain ⟨x,g⟩ := h
  exact ⟨x,dvd_trans (Nat.cast_dvd_cast a) g⟩

theorem polynomial_shift {m x y d : ℤ} (a : m ∣ x-y) (g : m ∣ y^2+d) :
    m ∣ x^2 + d := by
  have h := (residue (t:=0) (n:=d) a).mpr
  simpa [poly] using h (by simpa [poly] using g)

theorem join_roots {m n : ℕ} {d : ℤ} (c : Nat.Coprime m n) :
    root (m*n) d ↔ root m d ∧ root n d := by
  refine ⟨fun h => ⟨roots_down (dvd_mul_right _ _) h, roots_down (dvd_mul_left _ _) h⟩,?_⟩
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  have a : IsCoprime (m:ℤ) (n:ℤ) := c.isCoprime
  obtain ⟨u,v,g⟩ := a
  refine ⟨x*v*n + y*u*m,?_⟩
  rw [Nat.cast_mul]
  refine c.isCoprime.mul_dvd (polynomial_shift ?_ hx) (polynomial_shift ?_ hy)
  · exact ⟨u*(y-x), by linear_combination x*g⟩
  exact ⟨v*(x-y), by linear_combination y*g⟩

theorem mod_four (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rcases Int.even_or_odd x with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · left
    exact Int.dvd_iff_emod_eq_zero.mp ⟨y^2, by ring⟩
  right
  have h : 4 ∣ (2*y+1)^2-1 := ⟨y^2+y, by ring⟩
  omega

theorem fails_four : ¬ root 4 1 := by
  rintro ⟨x,h⟩
  have := mod_four x
  norm_num at h
  omega

theorem root_field {p : ℕ} [Fact p.Prime] : root p 1 ↔ p % 4 ≠ 3 := by
  rw [← ZMod.exists_sq_eq_neg_one_iff]
  constructor
  · rintro ⟨x,h⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_one,
        Int.cast_pow, pow_two] at h
    exact ⟨(x : ZMod p), (eq_neg_of_add_eq_zero_left h).symm⟩
  rintro ⟨x,h⟩
  refine ⟨x.cast, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_one, Int.cast_pow,
    ZMod.intCast_zmod_cast, pow_two, ← h, neg_add_cancel]

theorem odd_step {m p : ℤ} (d : p ∣ m) (z : ∃ t : ℤ, 2*t=p+1)
    {x : ℤ} (r : m ∣ x^2+1) : ∃ y : ℤ, m*p ∣ y^2+1 := by
  obtain ⟨t,h⟩ := z
  let v := x^2+1
  have e : (x+x*t*v)^2+1 = v * (-p + v*(2*t+x^2*t^2)) := by
    unfold v
    linear_combination -(x^2+1)*h
  have g : p ∣ -p + v*(2*t+x^2*t^2) :=
    dvd_add (dvd_refl p).neg_right (dvd_mul_of_dvd_left (dvd_trans d r) _)
  exact ⟨x+x*t*v, e.symm ▸ mul_dvd_mul r g⟩

theorem prime_tower {p : ℕ} (hp : Nat.Prime p) (odd : p ≠ 2) (a : p % 4 ≠ 3)
    (k : ℕ) : root (p^k) 1 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    by_cases g : k = 0
    · simpa [g] using (root_field (p:=p)).mpr a
    obtain ⟨x,r⟩ := ih
    have z : ∃ t : ℤ, 2*t=(p:ℤ)+1 := by
      have ho := hp.eq_two_or_odd.resolve_left odd
      exact ⟨((p:ℤ)+1)/2, by omega⟩
    have d : (p:ℤ) ∣ ↑(p^k : ℕ) := Nat.cast_dvd_cast (dvd_pow_self _ g)
    unfold root
    rw [pow_succ, Nat.cast_mul]
    exact odd_step d z r

end SplitArithmetic
