import SplitArithmetic.Spectrum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.PrimesCongruentOne

/-! One new prime preserves all positive answers on a finite list. -/
namespace SplitArithmetic

theorem residue_one {p : ℕ} [Fact p.Prime] (h : p % 8 = 1) (D : ℕ)
    (v : p ≡ 1 [MOD D]) : IsSquare (D : ZMod p) := by
  induction D using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q a =>
    by_cases g : q = 2
    · subst q
      rw [Nat.cast_ofNat]
      exact (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inl h)
    let : Fact q.Prime := ⟨a⟩
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p % 4 = 1) g,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr v]
    simp
  | mul x y l r =>
    rw [Nat.cast_mul]
    exact (l (v.of_dvd (dvd_mul_right _ _))).mul (r (v.of_dvd (dvd_mul_left _ _)))

theorem new_prime {p : ℕ} [Fact p.Prime] (h : p % 8 = 1) (D : ℕ)
    (v : p ≡ 1 [MOD D]) : root p D := by
  have g : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨u,hu⟩ := g.mul (residue_one h D v)
  refine ⟨u.val,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add,Int.cast_pow,Int.cast_natCast,
    Int.cast_natCast,ZMod.natCast_zmod_val,pow_two,← hu,neg_one_mul,neg_add_cancel]

theorem join_occurs {n p : ℕ} (d : (4*n).Coprime p) {D : ℤ} (r : root p D) :
    occurs (↑(n*p:ℕ)) D ↔ occurs n D := by
  have f (x : ℕ) : occurs x D ↔ root (4*x) D := by
    simp only [discriminant_test, root, Nat.cast_mul, Nat.cast_ofNat]
  rw [f, ← mul_assoc, join_roots d, f, and_iff_left r]

theorem select_prime (n : ℕ) {R : ℕ} (s : 0 < R) :
    ∃ p : ℕ, p.Prime ∧ 4*n < p ∧ p ≡ 1 [MOD R] ∧
      ∀ D : ℕ, D ∣ R → (occurs (↑(n*p:ℕ)) D ↔ occurs n D) := by
  obtain ⟨p,a,g,v⟩ := Nat.exists_prime_gt_modEq_one (4*n+1) (show 8*R ≠ 0 by positivity)
  let : Fact p.Prime := ⟨a⟩
  have u : p ≡ 1 [MOD R] := v.of_dvd (dvd_mul_left _ _)
  refine ⟨p,a,by omega,u,?_⟩
  intro D d
  have h : p % 8 = 1 := v.of_dvd (dvd_mul_right _ _)
  rcases Nat.eq_zero_or_pos n with rfl|b
  · rw [zero_mul]
  have c := a.coprime_iff_not_dvd.mpr (show ¬p ∣ (4*n) from
    fun t => (not_le.mpr (by omega : 4*n < p)) (Nat.le_of_dvd (by positivity) t))
  exact join_occurs c.symm (new_prime h D (u.of_dvd d))

end SplitArithmetic
