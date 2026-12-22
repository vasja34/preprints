module

public import CubicLifts.Rank

/-! Five hidden coefficients and a single normalised direction.
An explicit inverse on the five rows avoids any genericity premise. -/
@[expose] public section
namespace CubicLifts.Eleven
open Family Polynomial Finset
noncomputable section

instance prime : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩

def F (R : Type) [CommRing R] : R[X] := X^5 + X^3 + C 2*X + C 5
def H (k : ℕ) (i : Fin 5) : (Level 11 k)[X] := X^i.val
def slope (k : ℕ) (_ : Unit) : Level 11 k := 9
def x (i : Fin 5) : ZMod 11 := ![1,2,5,7,9] i
def t (i : Fin 5) : ZMod 11 := ![5,8,7,6,0] i

theorem equation (k : ℕ) :
    base (F (Level 11 k)) (H k) 0 = F (ZMod 11) := by simp [base,model,F,map_ofNat]

theorem contact_eq (a b : ZMod 11) :
    critical (F (ZMod 11)) 9 a b ↔
      a^5+a^3+2*a+5 = (9*a+b)^2 ∧ 5*a^4+3*a^2+2 = 2*9*(9*a+b) := by
  simp only [critical,line_eval,line_prime,sub_eq_zero]
  norm_num [F,derivative_mul,derivative_X_pow]

theorem contacts : ∀ a b, critical (F (ZMod 11)) 9 a b ↔
    ∃ i, x i = a ∧ t i = b := by
  simp only [contact_eq]
  decide +kernel

theorem good : Good (F (ZMod 11)) 9 := by
  constructor
  · simp only [contacts,forall_exists_index]
    decide +kernel
  · have h (a b : ZMod 11) :
        (derivative (derivative (line (F (ZMod 11)) 9 b))).eval a =
          20*a^3 + 6*a - 2*9^2 := by
      norm_num [line,F,derivative_mul,derivative_pow,derivative_X_pow]
      ring
    simp only [contacts,h]
    decide +kernel
  · simp only [contacts]
    decide +kernel

def coefficient (j i : Fin 5) : ZMod 11 :=
  ![![5,3,4,2,9], ![8,3,2,0,9], ![2,4,10,10,7], ![2,2,1,5,1], ![6,10,5,5,7]] j i

theorem inverse : ∀ i l, (∑ j, coefficient j i * (x j)^(l : Fin 5).val) =
    if l = i then 1 else 0 := by decide +kernel

theorem full (k : ℕ) : Full (F (Level 11 k)) (H k) (slope k) 0 := by
  intro v hv
  have h (j : Fin 5) : ∑ i, v i * (x j)^i.val = 0 := by
    have e := hv () (x j) (t j) (by
      rw [equation,slope,map_ofNat,contacts]
      exact ⟨j,rfl,rfl⟩)
    simpa [H] using e
  funext i
  have e : ∑ j, coefficient j i * ∑ l, v l * (x j)^l.val = 0 := by simp [h]
  simp only [Finset.mul_sum,mul_left_comm (coefficient _ i) (v _) _] at e
  rw [sum_comm] at e
  simpa only [← Finset.mul_sum,inverse,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,ite_true,Pi.zero_apply] using e

theorem five_coefficients (k : ℕ) :
    Function.Injective (observe (F (Level 11 k)) (H k) (slope k) 0) := by
  apply (rank_iff _ _ _ _ (by decide) _).mpr (full k)
  intro j
  rw [equation,slope,map_ofNat]
  exact good

end
end CubicLifts.Eleven
