-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import Mathlib

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators


namespace ArithmeticProofFramework

class CoordinateAlphabet (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

def BinaryIndex : Type := ℕ
instance : DecidableEq BinaryIndex := inferInstanceAs (DecidableEq ℕ)
instance : CoordinateAlphabet BinaryIndex := ⟨fun _ => 2, fun _ => le_rfl⟩

def MixedAlphabetIndex : Type := ℕ × ℕ
instance : DecidableEq MixedAlphabetIndex := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : CoordinateAlphabet MixedAlphabetIndex := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

variable (N : Type) [CoordinateAlphabet N] [DecidableEq N]

abbrev SampleSpace : Type := (n : N) → Fin (CoordinateAlphabet.size n)

abbrev SamplePartition : Type := Setoid (SampleSpace N)

variable {N}

instance (n : N) : NeZero (CoordinateAlphabet.size n) := ⟨by have := CoordinateAlphabet.two_le n; omega⟩

def coordinatePartition (I : Finset N) : SamplePartition N := Setoid.ker fun (ω : SampleSpace N) (n : I) => ω n

def outsidePartition (I : Finset N) : SamplePartition N := Setoid.ker fun (ω : SampleSpace N) (n : {n // n ∉ I}) => ω n

def SamplePartition.IsSupportedOn (Y : SamplePartition N) (I : Finset N) : Prop := coordinatePartition I ≤ Y

def Renaming (g : Equiv.Perm (SampleSpace N)) (I : Finset N) : Prop :=
  (∀ ω, (outsidePartition I) (g ω) ω) ∧ ∀ ω ω', (coordinatePartition I) ω ω' → (coordinatePartition I) (g ω) (g ω')

def IsRenaming (g : Equiv.Perm (SampleSpace N)) : Prop := ∃ I, Renaming g I

def SamplePartition.move (g : Equiv.Perm (SampleSpace N)) (Y : SamplePartition N) : SamplePartition N := Setoid.comap g.symm Y

def extendByZero (I : Finset N) (a : (n : I) → Fin (CoordinateAlphabet.size (n : N))) : SampleSpace N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
noncomputable def partitionEntropy (I : Finset N) (Y : SamplePartition N) : ℝ :=
  𝔼 a : (n : I) → Fin (CoordinateAlphabet.size (n : N)),
    -Real.log (dens (univ.filter fun b : (n : I) → Fin (CoordinateAlphabet.size (n : N)) =>
      Y (extendByZero I a) (extendByZero I b)) : ℝ)

abbrev PartitionPath (N : Type) [CoordinateAlphabet N] : Type := ℝ → Setoid ((n : N) → Fin (CoordinateAlphabet.size n))

namespace PartitionPath

def restrict (x : PartitionPath N) (I : Finset N) (t : ℝ) : SamplePartition N := x t ⊔ coordinatePartition I

structure IsFiltrationOn (x : PartitionPath N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → SamplePartition.IsSupportedOn (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.restrict I t ⊓ outsidePartition I

def IsFinitelySupportedFiltration (x : PartitionPath N) : Prop := ∃ I, x.IsFiltrationOn I
def IsNonnegativeFiltration (x : PartitionPath N) : Prop := x.IsFinitelySupportedFiltration ∧ ∀ t ≤ 0, x t = ⊥

noncomputable def F (Y : SamplePartition N) : PartitionPath N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
noncomputable def negativeStep (Y : SamplePartition N) (I : Finset N) : PartitionPath N :=
  fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ outsidePartition I else ⊤
noncomputable def zero : PartitionPath N := F ⊤
noncomputable def dilate (ξ : ℝ) (x : PartitionPath N) : PartitionPath N := fun t => x (t / ξ)
noncomputable def add (x x' : PartitionPath N) : PartitionPath N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
def move (g : Equiv.Perm (SampleSpace N)) (x : PartitionPath N) : PartitionPath N := fun t => SamplePartition.move g (x t)
noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : PartitionPath N) : PartitionPath N :=
  fun t => if t ≤ 0 then x.restrict I (t - ϱ) ⊓ outsidePartition I else x.restrict I (t - ϱ)

def OnCommonChain (I : Finset N) (x x' : PartitionPath N) : Prop :=
  x.IsFiltrationOn I ∧ x'.IsFiltrationOn I ∧ ∀ s t, x.restrict I s ≤ x'.restrict I t ∨ x'.restrict I t ≤ x.restrict I s

noncomputable def entropyQuantile (x : PartitionPath N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ partitionEntropy I (x.restrict I t)}

noncomputable def entropyProfilePairing (I : Finset N) (x x' : PartitionPath N) : ℝ :=
  ∫ h in (0 : ℝ)..partitionEntropy I (coordinatePartition I), x.entropyQuantile I h * x'.entropyQuantile I h

noncomputable def entropyProfileDist (I : Finset N) (x x' : PartitionPath N) : ℝ :=
  √(∫ h in (0 : ℝ)..partitionEntropy I (coordinatePartition I), (x.entropyQuantile I h - x'.entropyQuantile I h) ^ 2)

end PartitionPath

structure FilteredColumnSystem (N : Type) [CoordinateAlphabet N] (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → PartitionPath N
  β : κ → ℝ

namespace FilteredColumnSystem
variable {ρ κ ρ' κ' : Type}

def IsAdmissible [DecidableEq ρ] (Q : PartitionPath N → Prop) (s : FilteredColumnSystem N ρ κ) : Prop :=
  (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0

def IsSupportedOn (s : FilteredColumnSystem N ρ κ) (I : Finset N) : Prop := ∀ i, (s.x i).IsFiltrationOn I

def blockUpperTriangular (s : FilteredColumnSystem N ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem N ρ' κ') : FilteredColumnSystem N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩

def directSum (s : FilteredColumnSystem N ρ κ) (s' : FilteredColumnSystem N ρ' κ') : FilteredColumnSystem N (ρ ⊕ ρ') (κ ⊕ κ') := s.blockUpperTriangular 0 s'

def identitySystem [DecidableEq ρ] (x : ρ → PartitionPath N) (β : ρ → ℝ) : FilteredColumnSystem N ρ ρ := ⟨1, x, β⟩

def mapLabels (f : PartitionPath N → PartitionPath N) (s : FilteredColumnSystem N ρ κ) : FilteredColumnSystem N ρ κ := ⟨s.v, fun i => f (s.x i), s.β⟩

def withShifts (s : FilteredColumnSystem N ρ κ) (β : κ → ℝ) : FilteredColumnSystem N ρ κ := ⟨s.v, s.x, β⟩

noncomputable def evalIff (ξ : ℝ) (s : FilteredColumnSystem N ρ κ) : FilteredColumnSystem N ρ κ :=
  ⟨s.v, fun i => (s.x i).dilate ξ, fun i => ξ * s.β i⟩

def scaleAndShiftColumn [DecidableEq κ] (s : FilteredColumnSystem N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : FilteredColumnSystem N ρ κ :=
  ⟨fun j i' => if i' = i then q * s.v j i' else s.v j i', s.x,
    fun i' => if i' = i then s.β i' + c else s.β i'⟩

def twoColumnTest (x x' : PartitionPath N) (ϑ : ℝ) : FilteredColumnSystem N Unit Bool :=
  ⟨fun _ _ => 1, fun b => if b then x' else x, fun b => if b then ϑ else 0⟩

end FilteredColumnSystem

abbrev ColumnFunctional (N : Type) [CoordinateAlphabet N] : Type 1 := ∀ {ρ κ : Type}, FilteredColumnSystem N ρ κ → ℝ

structure IsRowAllocation {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

noncomputable def logWeightPlusEntropy {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

def IsShiftSubgradient {ρ κ : Type} [Fintype κ] (J : ColumnFunctional N) (s : FilteredColumnSystem N ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β, J s + ∑ i, sh i * (β i - s.β i) ≤ J (s.withShifts β)

structure ColumnFunctionalAxioms (Q : PartitionPath N → Prop) (f : ColumnFunctional N) : Prop where
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : FilteredColumnSystem N ρ κ) (s' : FilteredColumnSystem N ρ' κ'), s.IsAdmissible Q → s'.IsAdmissible Q →
    f (s.directSum s') = f s + f s'
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → PartitionPath N) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (FilteredColumnSystem.identitySystem x β) = ∑ j, β j
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : FilteredColumnSystem N ρ κ) (s' : FilteredColumnSystem N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
    (q : Matrix κ κ' ℤ), s.IsAdmissible Q → s'.IsAdmissible Q → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
    (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
  triangular : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : FilteredColumnSystem N ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem N ρ' κ'), s.IsAdmissible Q → s'.IsAdmissible Q →
    (s.blockUpperTriangular u s').IsAdmissible Q → f (s.directSum s') ≤ f (s.blockUpperTriangular u s')
  move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ)
    (g : Equiv.Perm (SampleSpace N)), s.IsAdmissible Q → IsRenaming g → f (s.mapLabels (PartitionPath.move g)) = f s
  context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (I I' : Finset N)
    (x' : PartitionPath N), s.IsAdmissible Q → s.IsSupportedOn I → Q x' → x'.IsFiltrationOn I' → Disjoint I I' →
    f (s.mapLabels fun x => x.add x') = f s
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (c : ℝ),
    s.IsAdmissible Q → f (s.withShifts fun i => s.β i + c) = f s + Fintype.card ρ * c

structure PrimeDefectAxioms (Q : PartitionPath N → Prop) (J : ColumnFunctional N) (Δ : ℕ → ColumnFunctional N) : Prop where
  columnFunctionalAxioms : ∀ ℓ, ℓ.Prime → ColumnFunctionalAxioms Q (Δ ℓ)
  prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s : FilteredColumnSystem N ρ κ) (i : κ), s.IsAdmissible Q → (s.scaleAndShiftColumn i ℓ 1).IsAdmissible Q → Δ ℓ (s.scaleAndShiftColumn i ℓ 1) = Δ ℓ s
  le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ),
    s.IsAdmissible Q → Δ ℓ s ≤ J s
  star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ), s.IsAdmissible Q →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, IsShiftSubgradient J s sh ∧ IsRowAllocation s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ logWeightPlusEntropy s.v w + ε

noncomputable def gaussianPositivePart (d ϑ : ℝ) : ℝ :=
  ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1

structure GaussianFunctionalAxioms (Q : PartitionPath N → Prop) (J : ColumnFunctional N) (Δ : ℕ → ColumnFunctional N) : Prop where
  columnFunctionalAxioms : ColumnFunctionalAxioms Q J
  primeDefectAxioms : PrimeDefectAxioms Q J Δ
  unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : FilteredColumnSystem N ρ κ)
    (i : κ) (q : ℤ), q ≠ 0 → s.IsAdmissible Q → (s.scaleAndShiftColumn i q 0).IsAdmissible Q → J (s.scaleAndShiftColumn i q 0) = J s
  scale : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (ξ : ℝ), 0 < ξ →
    s.IsAdmissible Q → J (s.evalIff ξ) = ξ * J s
  convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ), s.IsAdmissible Q →
    ConvexOn ℝ Set.univ fun β => J (s.withShifts β)
  pair : ∀ (I : Finset N) (x x' : PartitionPath N) (ϑ : ℝ), Q x → Q x' → PartitionPath.OnCommonChain I x x' →
    J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ

noncomputable def bivariateGaussianTail (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

end ArithmeticProofFramework
