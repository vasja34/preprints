module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section

/-!
The order of a quadruple is output row, output column, input row, input column.
Both the matrix map and the Choi matrix use this same convention.
-/

namespace FourChannels
open scoped MatrixOrder ComplexOrder
open Equiv Finset

structure Quad (D : Type) where
  a : D
  b : D
  i : D
  j : D
  deriving DecidableEq, Fintype

abbrev Table (D : Type) := Quad D → ℂ

variable {D W V : Type}

def Quad.map (x : Quad D) (f : D → W) : Quad W := ⟨f x.a, f x.b, f x.i, f x.j⟩

@[simp] theorem Quad.map_map (x : Quad D) (f : D → W) (g : W → V) :
    (x.map f).map g = x.map (fun v => g (f v)) := rfl

@[simp] theorem Quad.map_id (x : Quad D) : x.map (fun v => v) = x := rfl

def Quad.zip (x : Quad D) (y : Quad W) : Quad (D × W) :=
  ⟨(x.a, y.a), (x.b, y.b), (x.i, y.i), (x.j, y.j)⟩

def Quad.diag (a i : D) : Quad D := ⟨a,a,i,i⟩
def Quad.const (z : D) : Quad D := diag z z

theorem quad_card (D : Type) [Fintype D] : Fintype.card (Quad D) = Fintype.card D ^ 4 := by
  let e : Quad D ≃ D × D × D × D :=
    ⟨fun x => (x.a,x.b,x.i,x.j), fun y => ⟨y.1,y.2.1,y.2.2.1,y.2.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp [pow_succ, mul_assoc]

def Same (x y : Quad D) : Prop :=
  (x.a = x.b ↔ y.a = y.b) ∧ (x.a = x.i ↔ y.a = y.i) ∧
  (x.a = x.j ↔ y.a = y.j) ∧ (x.b = x.i ↔ y.b = y.i) ∧
  (x.b = x.j ↔ y.b = y.j) ∧ (x.i = x.j ↔ y.i = y.j)

def Covariant (T : Table D) (p : Perm D) : Prop := ∀ x, T (x.map p) = T x

def symmetry (T : Table D) : Subgroup (Perm D) where
  carrier := {p | Covariant T p}
  one_mem' _ := rfl
  mul_mem' {p q} hp hq x := (hp (x.map q)).trans (hq x)
  inv_mem' {p} hp x := by simpa using (hp (x.map p.symm)).symm

def act (p : Perm D) (X : Matrix D D ℂ) : Matrix D D ℂ :=
  Matrix.of fun i j => X (p.symm i) (p.symm j)

@[simp] theorem act_entry (p : Perm D) (X : Matrix D D ℂ) (i j : D) :
    act p X (p i) (p j) = X i j := by simp [act]

section Finite
variable [Fintype D]

def operate (T : Table D) : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ where
  toFun X := Matrix.of fun a b => ∑ i, ∑ j, T ⟨a,b,i,j⟩ * X i j
  map_add' X Y := by
    ext a b : 1
    simp [mul_add, sum_add_distrib]
  map_smul' c X := by
    ext a b : 1
    simp [mul_sum, mul_left_comm]

theorem operate_entry (T : Table D) (X : Matrix D D ℂ) (a b : D) :
    operate T X a b = ∑ i, ∑ j, T ⟨a,b,i,j⟩ * X i j := rfl

variable [DecidableEq D]

@[simp] theorem operate_unit (T : Table D) (a b i j : D) :
    operate T (Matrix.single i j 1) a b = T ⟨a,b,i,j⟩ := by
  simp [operate_entry, Matrix.single_apply, ite_and]

def entries (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) : Table D :=
  fun x => Φ (Matrix.single x.i x.j 1) x.a x.b

theorem entries_operate (T : Table D) : entries (operate T) = T := by
  funext x
  exact operate_unit T x.a x.b x.i x.j

theorem operate_entries (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) : operate (entries Φ) = Φ := by
  have expand (X : Matrix D D ℂ) :
      (∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ)) = X := by
    ext a b : 1
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  apply LinearMap.ext
  intro X
  conv_rhs => rw [← expand X]
  ext a b : 1
  simp only [operate_entry, entries, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_comm]

omit [Fintype D] in
theorem act_unit (p : Perm D) (i j : D) :
    act p (Matrix.single i j 1) = Matrix.single (p i) (p j) 1 := by
  ext a b : 1
  simp [act, Matrix.single_apply, Equiv.eq_symm_apply]

theorem covariant_iff (T : Table D) (p : Perm D) :
    Covariant T p ↔ ∀ X, operate T (act p X) = act p (operate T X) := by
  constructor
  · intro h X
    ext a b : 1
    obtain ⟨a, rfl⟩ := p.surjective a
    obtain ⟨b, rfl⟩ := p.surjective b
    rw [act_entry, operate_entry, operate_entry, ← Equiv.sum_comp p]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp p]
    refine sum_congr rfl fun j _ => ?_
    rw [act_entry, show T ⟨p a,p b,p i,p j⟩ = T ⟨a,b,i,j⟩ from h ⟨a,b,i,j⟩]
  · rintro h ⟨a,b,i,j⟩
    have e := congrArg (fun X : Matrix D D ℂ => X (p a) (p b)) (h (Matrix.single i j 1))
    simpa [act_unit, Quad.map] using e

def choi (T : Table D) : Matrix (D × D) (D × D) ℂ :=
  Matrix.of fun r s => T ⟨r.2,s.2,r.1,s.1⟩

def TP (T : Table D) : Prop := ∀ i j, ∑ a, T ⟨a,a,i,j⟩ = if i = j then 1 else 0

structure Channel (T : Table D) : Prop where
  positive : (choi T).PosSemidef
  trace : TP T

theorem tp_iff_trace (T : Table D) :
    TP T ↔ ∀ X, (operate T X).trace = X.trace := by
  constructor
  · intro h X
    simp only [Matrix.trace, Matrix.diag_apply, operate_entry]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    unfold TP at h
    simp_rw [← sum_mul, h]
    simp
  · intro h i j
    simpa [Matrix.trace, Matrix.single_apply, ite_and, eq_comm] using h (Matrix.single i j 1)

end Finite
end FourChannels
