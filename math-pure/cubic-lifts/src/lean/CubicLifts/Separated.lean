module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Tactic.Ring

/-! Two families of powers at a simple root. Their orders occupy disjoint
intervals modulo p. This is the independence step of the auxiliary polynomial
argument, including the case when the simple root is outside the base field. -/

@[expose] public section
namespace CubicLifts.Stepanov

open Polynomial Finset
variable {K : Type} [Field K] {A B T E p n : ℕ}

abbrev Box (A B : ℕ) := Fin B × Fin A

def exponent (p : ℕ) (i : Box A B) := p * i.1.val + i.2.val

noncomputable def packet (p : ℕ) (a : K) (w : Box A B → K) : K[X] :=
  ∑ i, C (w i) * (X - C a) ^ exponent p i

theorem exponent_inj (h : A ≤ p) : Function.Injective (exponent (A := A) (B := B) p) := by
  intro i j e
  unfold exponent at e
  have m := congrArg (· % p) e
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (i.2.isLt.trans_le h),
    Nat.mod_eq_of_lt (j.2.isLt.trans_le h)] at m
  have ep : p * i.1.val = p * j.1.val := Nat.add_right_cancel (m ▸ e)
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) ep)) (Fin.ext m)

theorem packet_shift (a : K) (w : Box A B → K) :
    taylor a (packet p a w) = ∑ i, C (w i) * X ^ exponent p i := by
  simp only [packet, map_sum, taylor_mul, taylor_C, taylor_pow, taylor_X_sub_C]

theorem packet_inj (h : A ≤ p) {a : K} {w : Box A B → K} (hz : packet p a w = 0) :
    w = 0 := by
  funext i
  have e := congrArg (fun Q : K[X] => (taylor a Q).coeff (exponent p i)) hz
  simp only [packet_shift, finsetSum_coeff, coeff_C_mul_X_pow, map_zero, coeff_zero] at e
  rw [sum_eq_single i] at e
  · simpa using e
  · intro j _ hj
    exact ite_eq_right (fun eq => hj (exponent_inj h eq.symm))
  · simp

theorem packet_order {a : K} {w : Box A B → K} (hz : packet p a w ≠ 0) :
    ∃ i : Box A B, rootMultiplicity a (packet p a w) = exponent p i := by
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  have e := coeff_natTrailingDegree_ne_zero.mpr (show taylor a (packet p a w) ≠ 0 from
    fun hh => hz (taylor_injective a (by rw [hh, map_zero])))
  rw [packet_shift] at e ⊢
  rw [finsetSum_coeff] at e
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero e
  refine ⟨i, ?_⟩
  rw [coeff_C_mul_X_pow] at hi
  exact of_not_not (fun h => hi (ite_eq_right h))

theorem simple_power {a : K} {F : K[X]} (hf : F ≠ 0)
    (hs : rootMultiplicity a F = 1) (n : ℕ) : rootMultiplicity a (F^n) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf), hs, ih]

theorem separated (hp : p = 2*n+1) (hA : A ≤ n) (hT : T ≤ n+1) {a : K} {F : K[X]}
    (hf : F ≠ 0) (hs : rootMultiplicity a F = 1)
    {w : (Box A B → K) × (Box T E → K)} (hw : w ≠ 0) :
    packet p a w.1 + F^n * packet p a w.2 ≠ 0 := by
  intro hz
  have hh : packet p a w.1 = -(F^n * packet p a w.2) := eq_neg_of_add_eq_zero_left hz
  have h2 : packet p a w.2 ≠ 0 := by
    intro h
    rw [h, mul_zero, neg_zero] at hh
    exact hw (Prod.ext (packet_inj (by omega) hh) (packet_inj (by omega) h))
  have h3 := mul_ne_zero (pow_ne_zero n hf) h2
  obtain ⟨i, hi⟩ := packet_order (show packet p a w.1 ≠ 0 by rw [hh]; exact neg_ne_zero.mpr h3)
  obtain ⟨j, hj⟩ := packet_order h2
  have h1 : rootMultiplicity a (-(1 : K[X])) = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot])
  rw [hh, ← neg_one_mul, rootMultiplicity_mul (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) h3),
    h1, zero_add, rootMultiplicity_mul h3, simple_power hf hs, hj] at hi
  unfold exponent at hi
  rw [show n + (p*j.1.val + j.2.val) = p*j.1.val + (n+j.2.val) by omega] at hi
  have h := congrArg (· % p) hi
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (show n+j.2.val < p by omega),
    Nat.mod_eq_of_lt (show i.2.val < p by omega)] at h
  omega

theorem packet_degree (p : ℕ) (a : K) (w : Box A B → K) :
    (packet p a w).natDegree ≤ p * (B-1) + (A-1) := by
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_C_mul_le _ _).trans ?_)
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_left p (by omega)) (by omega)

end CubicLifts.Stepanov
