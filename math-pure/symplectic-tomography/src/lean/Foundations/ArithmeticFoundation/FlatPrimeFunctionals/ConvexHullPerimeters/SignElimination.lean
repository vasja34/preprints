-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.Length

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure SignTypeValCondition (D : NodePosSigmaData B) (Z W : Type) : Type 1 where
  FrameCondition : Type
  TrdegOverCondition : Type
  Dc : D.J → Type
  [frameConditionAttribute : Fintype FrameCondition]
  [frameConditionSignElimination : DecidableEq FrameCondition]
  [frameConditionConvexHullPerimeters : Nonempty FrameCondition]
  [reducibleTrdegOverCondition : Fintype TrdegOverCondition]
  [reducibleInProof : DecidableEq TrdegOverCondition]
  [reducibleNonempty : Nonempty TrdegOverCondition]
  [reducibleConvexHullPerimeters : ∀ j, Fintype (Dc j)]
  [reducibleSignElimination : ∀ j, Nonempty (Dc j)]
  u : B → FrameCondition → Z → W
  θ : B → FrameCondition → Z → ℚ
  η : ∀ j, FrameCondition → Dc j → TrdegOverCondition → ℚ

attribute [instance] SignTypeValCondition.frameConditionAttribute SignTypeValCondition.frameConditionSignElimination SignTypeValCondition.frameConditionConvexHullPerimeters SignTypeValCondition.reducibleTrdegOverCondition SignTypeValCondition.reducibleInProof SignTypeValCondition.reducibleNonempty SignTypeValCondition.reducibleConvexHullPerimeters
  SignTypeValCondition.reducibleSignElimination

namespace SignTypeValCondition
variable {D : NodePosSigmaData B} (t : SignTypeValCondition D Z W)

def sumSmallGt (b : B) : ℝ := Real.log (Fintype.card t.FrameCondition) * sinInProof (D.valuationIdentityLength b) +
  Real.log (Fintype.card t.TrdegOverCondition) * ∑ j with D.nodeDist j = b, D.lengthInProof j

@[reducible] def SetoidMembershipSignElimination : D.A ⊕ D.J ⊕ D.J → Type := SetoidMembership (fun _ => t.FrameCondition) (SetoidMembership t.Dc fun _ => t.TrdegOverCondition)

def recInProof (T : FamImpl B Z W V X) (x : ∀ p, SetoidMembership X t.SetoidMembershipSignElimination p) : ℚ :=
  ∑ l : B → t.FrameCondition, if ∀ a, D.optionInProof a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.nodeDist j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.fderivEqMul (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def evalNeTop (i : D.C) : ℝ := Real.log (Fintype.card t.FrameCondition) * D.filterAffineMap i +
  ∑ j with D.hMapPostNode j = i, D.lengthInProof j * (Real.log (Fintype.card t.TrdegOverCondition) - Real.log (Fintype.card (t.Dc j)))

end SignTypeValCondition

def NodePosSigmaData.elimPosSignElimination (D : NodePosSigmaData B) (y : V → EuclideanPlane) : V ⊕ D.A ⊕ D.J ⊕ D.J → EuclideanPlane :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.submatrixEqMul j)) D.normEqCastGt))

end ArithmeticProofFramework.FlatRealization
