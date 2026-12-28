-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

structure PreorderMatrixColTagData (C R : Type) [Preorder C] [Preorder R] where
  N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0
  zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C), N b a 0 = 0
  col : ∀ {ι ι' κ} [Fintype ι] [Fintype ι'] [Fintype κ] (b : κ → R) (a : ι → C) (a' : ι' → C)
    (t : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ), (∀ i i', q i i' ≠ 0 → a' i' ≤ a i) → N b a' (t * q) ≤ N b a t
  row : ∀ {ι κ κ'} [Fintype ι] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C)
    (t : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ), (∀ k' k, p k' k ≠ 0 → b k ≤ b' k') → N b' a (p * t) ≤ N b a t
  block : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R)
    (a : ι → C) (a' : ι' → C) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ),
    N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = N b a t + N b' a' t' ∧
    N b a t + N b' a' t' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')

@[ext] structure Tag (C : Type) where
  c : C
  h : ℝ

instance (C : Type) : Preorder (Tag C) where
  le a b := a.c = b.c ∧ a.h ≤ b.h
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

def Tag.up {C : Type} (c : ℝ) (a : Tag C) : Tag C := ⟨a.c, a.h + c⟩
def Tag.existsCharZeroIsAlgClosed {C : Type} (a : Tag C) : Tag C := ⟨a.c, -a.h⟩
def Tag.map {C C' : Type} (f : C → C') (a : Tag C) : Tag C' := ⟨f a.c, a.h⟩
def Tag.mul {C C' : Type} (a : Tag C) (a' : Tag C') : Tag (C × C') := ⟨(a.c, a'.c), a.h + a'.h⟩

abbrev CardMonoCondition (C R : Type) : Type 1 := PreorderMatrixColTagData (Tag C) (Tag R)

namespace PreorderMatrixColTagData
variable {C R C' R' : Type}

def pull [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] (r : PreorderMatrixColTagData C R) (f : C' →o C) (g : R' →o R) :
    PreorderMatrixColTagData C' R' where
  N b a := r.N (g ∘ b) (f ∘ a)
  zero _ _ := r.zero _ _
  col _ _ _ t q h := r.col _ _ _ t q fun i i' e => f.mono (h i i' e)
  row _ _ _ t p h := r.row _ _ _ t p fun k k' e => g.mono (h k k' e)
  block b b' a a' t t' w := by
    rw [Sum.comp_elim, Sum.comp_elim]; exact r.block _ _ _ _ t t' w

def ackMembership [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R) (b : R) (a : C) : ℝ :=
  r.N (fun _ : Unit => b) (fun _ : Unit => a) 1

def matrixConvexHullPerimeters [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) :
    ℝ := r.N b a fun _ _ => 1

private theorem elim_bound_tag_preorder [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C) (a' : ι' → C) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ' ι ℚ) :
    r.N (Sum.elim b' b) (Sum.elim a' a) (Matrix.fromBlocks t' w 0 t) ≤
      r.N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 w t') := by
  classical
  have e : Matrix.fromBlocks t' w 0 t =
      (Matrix.fromBlocks 0 1 1 0 : Matrix (κ' ⊕ κ) (κ ⊕ κ') ℚ) *
        (Matrix.fromBlocks t 0 w t' * (Matrix.fromBlocks 0 1 1 0 : Matrix (ι ⊕ ι') (ι' ⊕ ι) ℚ)) := by
    simp [Matrix.fromBlocks_multiply]
  rw [e]
  refine (r.row (Sum.elim b b') _ _ _ _ ?_).trans (r.col _ _ _ _ _ ?_)
  · rintro (k | k) (k' | k') h <;> simp_all [Matrix.one_apply]
  · rintro (k | k) (k' | k') h <;> simp_all [Matrix.one_apply]

private theorem root_neg_le_neg_le {a b : Tag C} (h : a ≤ b) : b.existsCharZeroIsAlgClosed ≤ a.existsCharZeroIsAlgClosed := ⟨h.1.symm, _root_.neg_le_neg h.2⟩

theorem tag_identity_tag_preorder (r : CardMonoCondition C R) : ∃ r' : CardMonoCondition R C, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C)
    (a : ι → Tag R) (m : Matrix κ ι ℚ), r'.N b a m = r.N (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose := by
  refine ⟨{ N b a m := r.N (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose
            zero _ _ := r.zero _ _
            col b a a' t q h := ?_
            row b b' a t p h := ?_
            block b b' a a' t t' w := ?_ }, fun _ _ _ => rfl⟩
  · rw [Matrix.transpose_mul]
    exact r.row _ _ _ _ _ fun i' i e => root_neg_le_neg_le (h i i' e)
  · rw [Matrix.transpose_mul]
    exact r.col _ _ _ _ _ fun k k' e => root_neg_le_neg_le (h k' k e)
  · simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Sum.comp_elim]
    refine ⟨(r.block _ _ _ _ _ _ 0).1, ?_⟩
    rw [add_comm]
    exact (r.block _ _ _ _ _ _ w.transpose).2.trans (r.elim_bound_tag_preorder _ _ _ _ _ _ _)

def matrixGeneralLinearGroup (r : CardMonoCondition C R) : CardMonoCondition R C := r.tag_identity_tag_preorder.choose

theorem tag_identity (r : CardMonoCondition C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C) (a : ι → Tag R)
    (m : Matrix κ ι ℚ) : r.matrixGeneralLinearGroup.N b a m = r.N (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose :=
  r.tag_identity_tag_preorder.choose_spec b a m

structure LocSubmoduleConditionScalarSubmoduleMaps (r : CardMonoCondition C R) : Prop where
  col : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N b (Tag.up c ∘ a) m : ℝ) = Real.exp c * r.N b a m
  row : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N (Tag.up c ∘ b) a m : ℝ) = Real.exp (-c) * r.N b a m

def TagMatrixCondition (r : CardMonoCondition C R) (u u₀ : C) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ (Option ι) ℚ) (h : ℝ),
    r.N b (fun o => o.elim ⟨u, h⟩ a) m ≤ r.N b (fun o => o.elim ⟨u₀, h⟩ a) m

def TagMatrixConditionTagPreorder (r : CardMonoCondition C R) (τ t₀ : R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix (Option κ) ι ℚ) (h : ℝ),
    r.N (fun o => o.elim ⟨τ, h⟩ b) a m ≤ r.N (fun o => o.elim ⟨t₀, h⟩ b) a m

end PreorderMatrixColTagData

section subFinrank
variable {M : SubmoduleSystem.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
def det_ne_zero_trunc_comap_eq (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : M.Sub μ := univ.sup fun i => SubmoduleSystem.Sub.columnImage (fun m => q m i) (U i)
def mvPolynomialIffEval (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : M.Sub μ := univ.inf fun k => (K k).comap fun _ m => p k m
end subFinrank

structure PreorderSubMonotoneTagData {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R) where
  M : CompleteMeasuredSubmoduleSystem.{0} ℚ
  U : C → M.toSubmoduleSystem.Sub Unit
  K : R → M.toSubmoduleSystem.Sub Unit
  monotoneSymm : Monotone U
  monotoneMvPolynomialIdentity : Monotone K
  rel_eq : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
    (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), M.rel (det_ne_zero_trunc_comap_eq q (U ∘ a)) (mvPolynomialIffEval p (K ∘ b)) = r.N b a (p * q)

namespace PreorderSubMonotoneTagData
variable {C R C' R' : Type} [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] {r r' : PreorderMatrixColTagData C R}

abbrev Sub (ρ : PreorderSubMonotoneTagData r) (ι : Type) := ρ.M.toSubmoduleSystem.Sub ι

def pull (ρ : PreorderSubMonotoneTagData r) (f : C' →o C) (g : R' →o R) : PreorderSubMonotoneTagData (r.pull f g) where
  M := ρ.M
  U := ρ.U ∘ f
  K := ρ.K ∘ g
  monotoneSymm := ρ.monotoneSymm.comp f.mono
  monotoneMvPolynomialIdentity := ρ.monotoneMvPolynomialIdentity.comp g.mono
  rel_eq a b p q := ρ.rel_eq (f ∘ a) (g ∘ b) p q

def low (ρ : PreorderSubMonotoneTagData r) {κ : Type} [Fintype κ] (b : κ → R) : ρ.Sub Unit := univ.inf (ρ.K ∘ b)
def high (ρ : PreorderSubMonotoneTagData r) {ι : Type} [Fintype ι] (a : ι → C) : ρ.Sub Unit := univ.sup (ρ.U ∘ a)

inductive SubInfinitePlaceBasicTagCases (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') {infinitePlaceInProof : Type} [Fintype infinitePlaceInProof] (b₀ : infinitePlaceInProof → R) :
    ∀ (ι : Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
  | basic {ι κ ν μ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] (a : ι → C) (b : κ → R)
      (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (m : Matrix μ ν ℚ) :
      SubInfinitePlaceBasicTagCases ρ ρ' b₀ μ ((det_ne_zero_trunc_comap_eq q (ρ.U ∘ a) ⊓ mvPolynomialIffEval p (ρ.K ∘ b)).map m ⊔ (ρ.low b₀).pow μ)
        ((det_ne_zero_trunc_comap_eq q (ρ'.U ∘ a) ⊓ mvPolynomialIffEval p (ρ'.K ∘ b)).map m ⊔ (ρ'.low b₀).pow μ)
  | sup {ι : Type} [Fintype ι] {A B A' B'} : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A' → SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι B B' →
      SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι (A ⊔ B) (A' ⊔ B')
  | inf {ι : Type} [Fintype ι] {A B A' B'} : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A' → SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι B B' →
      SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι (A ⊓ B) (A' ⊓ B')
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A'} : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A' →
      SubInfinitePlaceBasicTagCases ρ ρ' b₀ κ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ)
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A' B B'} : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A' →
      SubInfinitePlaceBasicTagCases ρ ρ' b₀ κ B B' → SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι (A ⊓ B.comap t) (A' ⊓ B'.comap t)
  | lim {ι : Type} [Fintype ι] {A : ℕ → ρ.Sub ι} {A' : ℕ → ρ'.Sub ι} {B B'} : (∀ n, SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι (A n) (A' n)) →
      Tendsto (fun n => ρ.M.rel (A n) B + ρ.M.rel B (A n)) atTop (𝓝 0) →
      Tendsto (fun n => ρ'.M.rel (A' n) B' + ρ'.M.rel B' (A' n)) atTop (𝓝 0) → SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι B B'

open Classical in
def aevalEqRange {C R : Type} {r : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.Sub Unit :=
  if h : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G then h.choose else ⊤

end PreorderSubMonotoneTagData
end ArithmeticProofFramework.FlatRealization
