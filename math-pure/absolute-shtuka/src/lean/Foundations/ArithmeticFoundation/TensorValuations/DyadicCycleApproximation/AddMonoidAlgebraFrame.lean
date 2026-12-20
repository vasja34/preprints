-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.SubmoduleSpanCondition

@[expose] public section

open Finset

namespace ArithmeticProofFramework.DyadicCycleBound
noncomputable section

abbrev MatrixAddMonoidAlgebraFrame := ℕ →₀ ℤ
abbrev SubmoduleAddMonoidAlgebraFrame := AddMonoidAlgebra ℤ MatrixAddMonoidAlgebraFrame

def mono (i : ℕ) (p : SignType × ℤ) : SubmoduleAddMonoidAlgebraFrame := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def normEqCastGt (e : MatrixAddMonoidAlgebraFrame) : SubmoduleAddMonoidAlgebraFrame := AddMonoidAlgebra.single e 1

def supportLeUniv (e : MatrixAddMonoidAlgebraFrame) : ℤ := e.sum fun _ a => a
def lengthInProof (e : MatrixAddMonoidAlgebraFrame) : ℕ := e.sum fun _ a => a.natAbs

def idealEqLog (D : ℕ) (w : SubmoduleAddMonoidAlgebraFrame) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((lengthInProof e : ℝ) / D)

def CoeffSupportCondition (lo hi : ℕ) (w : SubmoduleAddMonoidAlgebraFrame) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def coeffSum (P : MatrixAddMonoidAlgebraFrame → Prop) (w : SubmoduleAddMonoidAlgebraFrame) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-supportLeUniv e) else 0
def ev (w : SubmoduleAddMonoidAlgebraFrame) : ℚ := coeffSum (fun _ => True) w

def RangeSubmoduleCondition (H : ℕ → ℕ) (i : ℕ) (e : MatrixAddMonoidAlgebraFrame) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def comapBoundZeroLeOneLe (H : ℕ → ℕ) (i : ℕ) (w : SubmoduleAddMonoidAlgebraFrame) : ℚ := coeffSum (RangeSubmoduleCondition H i) w

def CoreCondition (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def MatrixFinsuppCondition (i : ℕ) (g' g : SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∀ P : MatrixAddMonoidAlgebraFrame → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, coeffSum P (L * g') = coeffSum P (L * g)

def AddMonoidAlgebraConditionAddMonoidAlgebraFrame (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure AddMonoidAlgebraData where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev ThreeSymbols := Option Bool

open Classical in
structure ConstVarSaturationData (D i : ℕ) (p : AddMonoidAlgebraData) (I : Prop) (g : ThreeSymbols → SubmoduleAddMonoidAlgebraFrame) : Prop where
  ep_impl : ∀ s, CoeffSupportCondition i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : AddMonoidAlgebraConditionAddMonoidAlgebraFrame (-p.b) (ev (g (some false)))
  div : AddMonoidAlgebraConditionAddMonoidAlgebraFrame p.ζ (ev (g (some true)))
  norm : ∀ s, idealEqLog D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  valuePosValFrameCellsData : 0 < D

def Frame.Flat (frameInProof : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ frameInProof.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → frameInProof.H j = h
lemma Frame.Flat.intermediate_field_gt {frameInProof : Frame} {i i' h j j' : ℕ} (H : frameInProof.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    frameInProof.Flat j j' h := by
  obtain ⟨a, b, c⟩ := H
  refine ⟨by omega, ?_, fun k p q => c k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | l
  exacts [b, (c _ (by omega) (by omega)).le]

def AddMonoidAlgebraData.SignIdentityWittVectorCondition (p : AddMonoidAlgebraData) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def IdealMvPowerSeriesAddMonoidAlgebraFrame {X Y : Type} (n : ℝ) (T : X → Y → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → SubmoduleAddMonoidAlgebraFrame) (B : M → Y → SubmoduleAddMonoidAlgebraFrame), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end ArithmeticProofFramework.DyadicCycleBound
