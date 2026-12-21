-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Loc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory
open Flat (vleft)

structure PostCarrierPostNode : Type 1 where
  L : Type
  X : L → Type
  [blankPlanarTensorFamilies : Fintype L]
  [blankIsomorphic : DecidableEq L]
  [hFinitePlaceIdentity : ∀ l, Fintype (X l)]
  d : L → EuclideanPlane
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  hBlankEqZero : ∀ l, wt l (blank l) = 0

attribute [instance] PostCarrierPostNode.blankPlanarTensorFamilies PostCarrierPostNode.blankIsomorphic PostCarrierPostNode.hFinitePlaceIdentity

inductive WeierstrassCurveSubmodule (L : Type) : Type
  | o | z | t
  | hidImpl (l : L)
  deriving DecidableEq

namespace WeierstrassCurveSubmodule
variable {L : Type}

def isomorphic_impl_isomorphic (L : Type) : Option (Option (Option L)) ≃ WeierstrassCurveSubmodule L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => hidImpl l
  invFun | o => none | z => some none | t => some (some none) | hidImpl l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (WeierstrassCurveSubmodule L) := Fintype.ofEquiv _ (isomorphic_impl_isomorphic L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : WeierstrassCurveSubmodule L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (hidImpl l) := by
  rw [← (isomorphic_impl_isomorphic L).prod_comp]
  simp only [Fintype.prod_option, mul_assoc]
  rfl

@[reducible] def EvalEqZeroIsomorphic (O Z K : Type) (X : L → Type) : WeierstrassCurveSubmodule L → Type := WeierstrassCurveSubmodule.rec O Z K X

def recIsomorphic {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) : ∀ v, EvalEqZeroIsomorphic O Z K X v :=
  WeierstrassCurveSubmodule.rec a b k x

def encodeBound (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, EvalEqZeroIsomorphic O Z K X v where
  toFun p := recIsomorphic p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (hidImpl l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem points_ne_mv_polynomial {O Z K : Type} {X : L → Type} (x : ∀ v, EvalEqZeroIsomorphic O Z K X v) : ∃ a b k y, x = recIsomorphic a b k y :=
  ⟨_, _, _, _, ((encodeBound O Z K X).right_inv x).symm⟩

end WeierstrassCurveSubmodule

def PostCarrierPostNode.surjectiveIffValuation (H : PostCarrierPostNode) (h s : ℝ) : WeierstrassCurveSubmodule H.L → EuclideanPlane := WeierstrassCurveSubmodule.rec 0 !₂[0, h] !₂[0, s] H.d

structure SubringIsomorphic (H : PostCarrierPostNode) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [blankAttribute : Fintype O]
  [zModIsClosedIInterProdPUnit : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] SubringIsomorphic.blankAttribute SubringIsomorphic.zModIsClosedIInterProdPUnit

namespace SubringIsomorphic
variable {H : PostCarrierPostNode} {K : Type} [Fintype K]

@[reducible] def recZMod (A : SubringIsomorphic H K) (h s : ℝ) : KroneckerMapTraceEnd where
  V := WeierstrassCurveSubmodule H.L
  X := WeierstrassCurveSubmodule.EvalEqZeroIsomorphic A.O A.Z K H.X
  hFinitePlaceIdentity := WeierstrassCurveSubmodule.rec A.blankAttribute A.zModIsClosedIInterProdPUnit inferInstance H.hFinitePlaceIdentity
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.hidImpl l)
  y := H.surjectiveIffValuation h s
  wt := WeierstrassCurveSubmodule.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  finsuppStrictBound := 0

variable {A B C : SubringIsomorphic H K} {h s G : ℝ}

theorem rec_z_mod_eq_sum (A : SubringIsomorphic H K) (h s : ℝ) (a b k x) :
    (A.recZMod h s).supportLeUniv (WeierstrassCurveSubmodule.recIsomorphic a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  have : (A.recZMod h s).supportLeUniv (WeierstrassCurveSubmodule.recIsomorphic a b k x) = A.w a + 0 + 0 + ∑ l, H.wt l (x l) + 0 :=
    congrArg (· + (0 : ℝ)) (WeierstrassCurveSubmodule.sum_eq _)
  simpa using this

theorem rec_z_mod_identity (A : SubringIsomorphic H K) (h s : ℝ) (a b k) : (A.recZMod h s).supportLeUniv (WeierstrassCurveSubmodule.recIsomorphic a b k H.blank) = A.w a := by
  simp [rec_z_mod_eq_sum, H.hBlankEqZero]

def MeasureSubgroupEquivCondition (A B : SubringIsomorphic H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧ ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem MeasureSubgroupEquivCondition.eval_distinct (hr : A.MeasureSubgroupEquivCondition B) (h s : ℝ) : (A.recZMod h s).ZXCondition (B.recZMod h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M : WeierstrassCurveSubmodule H.L → (∀ v, (A.recZMod h s).X v) → (∀ v, (B.recZMod h s).X v) → ℚ := fun v x x' =>
    WeierstrassCurveSubmodule.rec (P (x .o) (x' .o)) (Q (x .z) (x' .z)) (if x' .t = x .t then 1 else 0)
      (fun l => if x' (.hidImpl l) = x (.hidImpl l) then 1 else 0) v
  have key : ∀ a b k x a' b' k' x', ∏ v, M v (WeierstrassCurveSubmodule.recIsomorphic a b k x) (WeierstrassCurveSubmodule.recIsomorphic a' b' k' x') =
      if k' = k ∧ x' = x then P a a' * Q b b' else 0 := fun a b k x a' b' k' x' => by
    rw [WeierstrassCurveSubmodule.prod_eq]
    change P a a' * Q b b' * (if k' = k then 1 else 0) * ∏ l, (if x' l = x l then (1 : ℚ) else 0) = _
    rw [prod_ite_zero]
    by_cases hk : k' = k <;> simp [hk, funext_iff]
  refine KroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases.eval_distinct (prod_identity_loc (H.surjectiveIffValuation h s) M ?_ ?_ ?_)
  · rintro (_ | _ | _ | l) x₁ x₂ x₁' x₂' e e'
    · simp only [M, e .o rfl, e' .o rfl]
    · simp only [M, e .z rfl, e' .z rfl]
    · simp only [M, e .t rfl, e' .t rfl]
    · simp only [M, e (.hidImpl l) rfl, e' (.hidImpl l) rfl]
  · intro x
    obtain ⟨a, b, k, x, rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial x
    refine (hT a b k x).trans (Eq.trans ?_ (@Equiv.sum_comp _ _ _ _ (_) _ (WeierstrassCurveSubmodule.encodeBound B.O B.Z K H.X) _))
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    change _ = ∑ k', ∑ x', (∏ v, M v (WeierstrassCurveSubmodule.recIsomorphic a b k x) (WeierstrassCurveSubmodule.recIsomorphic a' b' k' x')) * B.T a' b' k' x'
    simp [key, ite_and]
  · intro x x' _ h1
    obtain ⟨a, b, k, x, rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial x
    obtain ⟨a', b', k', x', rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial x'
    rw [key] at h1
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := ite_ne_right_iff.1 h1
    rw [rec_z_mod_eq_sum, rec_z_mod_eq_sum]
    exact add_le_add_left (hw _ _ (left_ne_zero_of_mul h2)) _

omit [Fintype K] in
theorem MeasureSubgroupEquivCondition.ite_mul_ite_ne_right_iff (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.MeasureSubgroupEquivCondition B := by
  classical
  refine ⟨fun a a' => if a' = f a then 1 else 0, fun b b' => if b' = g b then 1 else 0, fun a b k x => ?_,
    fun a a' h => ?_⟩
  · simp [hT, ite_mul]
  · rw [(ite_ne_right_iff.1 h).1]
    exact hw a

@[reducible] def add (A B : SubringIsomorphic H K) : SubringIsomorphic H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => SubringIsomorphic.add

omit [Fintype K] in
theorem MeasureSubgroupEquivCondition.elim_sum_sum_type (hr : A.MeasureSubgroupEquivCondition B) (C : SubringIsomorphic H K) : (A ⊞ C).MeasureSubgroupEquivCondition (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0,
    Sum.elim (fun b => Sum.elim (Q b) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b <;> simp [hT]
  · rintro (a | a) (a' | a') h
    · exact hw a a' h
    · exact absurd rfl h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

omit [Fintype K] in
theorem swap_le_rfl (A B : SubringIsomorphic H K) : (A ⊞ B).MeasureSubgroupEquivCondition (B ⊞ A) :=
  .ite_mul_ite_ne_right_iff Sum.swap Sum.swap (by rintro (_ | _) (_ | _) <;> rfl) (by rintro (_ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem equiv_sum_assoc (A B C : SubringIsomorphic H K) : ((A ⊞ B) ⊞ C).MeasureSubgroupEquivCondition (A ⊞ B ⊞ C) :=
  .ite_mul_ite_ne_right_iff (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> exact le_rfl)

omit [Fintype K] in
theorem equiv_sum_assoc_isomorphic (A B C : SubringIsomorphic H K) : (A ⊞ B ⊞ C).MeasureSubgroupEquivCondition ((A ⊞ B) ⊞ C) :=
  .ite_mul_ite_ne_right_iff (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm (by rintro (_ | _ | _) (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem inl_le_rfl_isomorphic (A B : SubringIsomorphic H K) : A.MeasureSubgroupEquivCondition (A ⊞ B) := .ite_mul_ite_ne_right_iff .inl .inl (fun _ _ => rfl) fun _ => le_rfl

end SubringIsomorphic
end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
