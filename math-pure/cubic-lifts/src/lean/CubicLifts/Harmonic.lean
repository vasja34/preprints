module

public import CubicLifts.Profile
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Exact complex values and integral power-basis differences. -/

@[expose] public section
namespace CubicLifts
open Finset Polynomial
noncomputable section

variable {q : ℕ} [NeZero q]

def harmonic (c d : ZMod q × ZMod q) : ℂ :=
  ∑ P : ZMod q × ZMod q with cubic c P = 0, ZMod.stdAddChar (phase d P)

def amplitude (n : ZMod q → ℤ) : ℂ :=
  ∑ t, (n t : ℂ) * ZMod.stdAddChar t

theorem harmonic_profile (c d : ZMod q × ZMod q) :
    harmonic c d = amplitude (fun t => profile c d t) := by
  unfold harmonic amplitude
  rw [← sum_fiberwise (univ.filter fun P => cubic c P = 0) (phase d)]
  apply sum_congr rfl
  intro t _
  rw [filter_filter]
  change ∑ P ∈ points c d t, _ = _
  calc
    _ = ∑ _P ∈ points c d t, ZMod.stdAddChar t := sum_congr rfl (by
      intro P hp
      rw [(mem_filter.mp hp).2.2])
    _ = _ := by simp [profile,nsmul_eq_mul]

theorem primitive_phase (q : ℕ) [NeZero q] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod q)) q := by
  constructor
  · rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,CharP.cast_eq_zero,
      AddChar.map_zero_eq_one]
  · intro l hl
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,
      ← (ZMod.stdAddChar (N := q)).map_zero_eq_one,ZMod.injective_stdAddChar.eq_iff] at hl
    exact (ZMod.natCast_eq_zero_iff _ _).mp hl

def countPolynomial (n : ZMod q → ℤ) : ℚ[X] := ∑ i, C (n i : ℚ) * X ^ i.val

theorem evaluate_counts (n : ZMod q → ℤ) :
    aeval (ZMod.stdAddChar (1 : ZMod q)) (countPolynomial n) = amplitude n := by
  rw [countPolynomial, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul, aeval_C, map_pow, aeval_X, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    mul_one,ZMod.natCast_zmod_val]
  simp

theorem coordinate_unique (n : ZMod q → ℤ) (he : amplitude n = 0)
    (hz : ∀ t, q.totient ≤ t.val → n t = 0) : ∀ t, n t = 0 := by
  let ζ := ZMod.stdAddChar (1 : ZMod q)
  have hv : aeval ζ (countPolynomial n) = 0 := (evaluate_counts n).trans he
  have hn : (countPolynomial n).natDegree ≤ q.totient - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    by_cases hi : q.totient ≤ i.val
    · simp [hz i hi]
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have h0 : countPolynomial n = 0 := by
    by_contra h
    have hdeg := natDegree_le_of_dvd (minpoly.dvd ℚ ζ hv) h
    dsimp [ζ] at hdeg
    rw [← (primitive_phase q).minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (NeZero.pos q)), natDegree_cyclotomic] at hdeg
    have := Nat.totient_pos.mpr (NeZero.pos q)
    omega
  intro t
  have hc := congrArg (fun f : ℚ[X] => f.coeff t.val) h0
  simp only [countPolynomial,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero,
    (ZMod.val_injective q).eq_iff,sum_ite_eq,mem_univ,ite_true] at hc
  exact_mod_cast hc

theorem invariant_vanishes {n : ZMod q → ℤ} {z : ZMod q} (hz : z ≠ 0)
    (hn : ∀ t, n (t+z) = n t) : amplitude n = 0 := by
  have h : amplitude n * ZMod.stdAddChar z = amplitude n := by
    unfold amplitude
    rw [sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight z)
    intro t
    change _ = (n (t+z) : ℂ) * ZMod.stdAddChar (t+z)
    rw [hn, AddChar.map_add_eq_mul,mul_assoc]
  have h' : ZMod.stdAddChar z ≠ 1 := fun he =>
    hz (ZMod.injective_stdAddChar (he.trans (AddChar.map_zero_eq_one _).symm))
  exact (mul_eq_zero.mp (show amplitude n * (ZMod.stdAddChar z - 1) = 0 by
    rw [mul_sub,h,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr h')

theorem amplitude_sub (n m : ZMod q → ℤ) :
    amplitude (n-m) = amplitude n - amplitude m := by
  simp only [amplitude,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]

end
end CubicLifts
