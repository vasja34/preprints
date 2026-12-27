module

public import FourChannels.Powers

@[expose] public section
noncomputable section

namespace FourChannels
open Matrix Finset
open scoped MatrixOrder ComplexOrder

inductive Kind
  | identity
  | dephase
  | mixed
  | uniform
  deriving DecidableEq, Fintype

open Kind
variable {D : Type} [Fintype D] [DecidableEq D]

/-- Each entry is a fixed scalar times an equality test. -/
def standard (D : Type) [Fintype D] [DecidableEq D] : Kind → Table D
  | identity => fun x => if x.a = x.i ∧ x.b = x.j then 1 else 0
  | dephase => fun x => if x.a = x.i ∧ x.b = x.j ∧ x.i = x.j then 1 else 0
  | mixed => fun x => if x.a = x.b ∧ x.i = x.j then (Fintype.card D : ℂ)⁻¹ else 0
  | uniform => fun x => if x.i = x.j then (Fintype.card D : ℂ)⁻¹ else 0

def Listed (T : Table D) : Prop := ∃ e, T = standard D e

theorem action_formulas (X : Matrix D D ℂ) :
    operate (standard D identity) X = X ∧
    operate (standard D dephase) X = Matrix.diagonal (fun a => X a a) ∧
    operate (standard D mixed) X = (X.trace / (Fintype.card D : ℂ)) • (1 : Matrix D D ℂ) ∧
    operate (standard D uniform) X = Matrix.of (fun _ _ => X.trace / (Fintype.card D : ℂ)) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext a b : 1
    simp [operate_entry, standard, ite_and]
  · ext a b : 1
    simp [operate_entry, standard, ite_and, Matrix.diagonal_apply]
    split <;> grind
  · ext a b : 1
    by_cases h : a = b <;>
      simp [operate_entry, standard, h, Matrix.trace, div_eq_mul_inv, ← sum_mul, mul_comm]
  · ext a b : 1
    simp [operate_entry, standard, Matrix.trace, div_eq_mul_inv, ← sum_mul, mul_comm]

theorem standard_positive (e : Kind) : (choi (standard D e)).PosSemidef := by
  let v : D × D → ℂ := fun x => if x.2 = x.1 then 1 else 0
  have r : 0 ≤ (Fintype.card D : ℝ)⁻¹ := by positivity
  cases e with
  | identity =>
    have he : choi (standard D identity) = vecMulVec v (star v) := by
      ext x y : 1
      simp [choi, standard, vecMulVec_apply, v, ite_and]
      split_ifs <;> rfl
    rw [he]
    exact posSemidef_vecMulVec_self_star v
  | dephase =>
    have he : choi (standard D dephase) = Matrix.diagonal v := by
      ext ⟨i,a⟩ ⟨j,b⟩ : 1
      simp [choi, standard, Matrix.diagonal_apply, v]
      split_ifs <;> grind
    rw [he, Matrix.posSemidef_diagonal_iff]
    intro x
    simp only [v]
    split <;> simp
  | mixed =>
    have he : choi (standard D mixed) =
        (Fintype.card D : ℝ)⁻¹ • (1 : Matrix (D × D) (D × D) ℂ) := by
      ext ⟨i,a⟩ ⟨j,b⟩ : 1
      simp [choi, standard, Matrix.one_apply, Complex.real_smul, and_comm]
    rw [he]
    exact PosSemidef.one.smul r
  | uniform =>
    have he : choi (standard D uniform) =
        (Fintype.card D : ℝ)⁻¹ • (1 : Matrix D D ℂ).submatrix Prod.fst Prod.fst := by
      ext x y : 1
      simp [choi, standard, Matrix.one_apply, Complex.real_smul]
    rw [he]
    exact (PosSemidef.one.submatrix Prod.fst).smul r

theorem standard_channel [Nonempty D] (e : Kind) : Channel (standard D e) := by
  have h : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨standard_positive e, fun i j => ?_⟩
  by_cases he : i = j
  · subst j
    cases e <;> simp [standard, h]
  · cases e <;> simp [standard, he]

theorem product_indicator {k : ℕ} (p : Fin k → Prop) [DecidablePred p] (z : ℂ) :
    (∏ l, if p l then z else 0) = if ∀ l, p l then z ^ k else 0 := by
  rw [Fintype.prod_ite_zero (f := fun _ => z)]
  simp

theorem standard_power (e : Kind) (k : ℕ) :
    power (standard D e) k = standard (Word D k) e := by
  funext x
  cases e <;> simp only [power, Quad.map, standard]
    <;> erw [product_indicator] <;> simp [forall_and, funext_iff, Word, inv_pow]

theorem standard_covariant (e : Kind) (p : Equiv.Perm D) :
    Covariant (standard D e) p := by
  intro x
  cases e <;> simp [standard, Quad.map]

theorem Listed.universal {T : Table D} (h : Listed T) : Universal T := by
  obtain ⟨e,rfl⟩ := h
  intro k _ p
  rw [standard_power]
  exact standard_covariant _ _

/-- The two replacement maps agree on every diagonal output measurement. -/
theorem same_diagonal (X : Matrix D D ℂ) (a : D) :
    operate (standard D mixed) X a a = operate (standard D uniform) X a a := by
  rw [(action_formulas X).2.2.1, (action_formulas X).2.2.2]
  simp

end FourChannels
