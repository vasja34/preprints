-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.KroneckerTrace
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.UniformDyadicSamples
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.AevalIff

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

open Classical in
def singleIdentityUltrafilterRec (x : PartitionPath BinaryIndex) : Finset ℝ :=
  if h : ∃ E, RenamingConditionUniformDyadicSamples x E then h.choose.filter fun e => ∀ E, RenamingConditionUniformDyadicSamples x E → e ∈ E else ∅

open Classical in
def cMFieldPropertiesPlanarTensorFamilies (I : Finset BinaryIndex) (j : ℕ) (x : PartitionPath BinaryIndex) (E : Finset ℝ) : MvPolynomialMatrix (UniformDyadicSample I j) where
  L := Option E
  X := Option.rec (UniformDyadicSample I j) fun _ => OnePointZModCondition I j
  hFinitePlaceIdentity := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ e : E, z (some e) = ω.lab (x e) then 1 else 0
  d o := o.elim 0 fun e => !₂[e * derivMemW j, 0]
  wt _ _ := 0
  finsuppStrictBound := -ioiLogUniv x I j

def cMFieldPropertiesUltrafilterRec (I : Finset BinaryIndex) (j : ℕ) (x : PartitionPath BinaryIndex) : MvPolynomialMatrix (UniformDyadicSample I j) := cMFieldPropertiesPlanarTensorFamilies I j x (singleIdentityUltrafilterRec x)

abbrev elimDistinct : Ultrafilter ℕ := hyperfilter ℕ

def TagMatrixConditionUltrafilterRec (F : Flat) (r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop :=
  ∀ (I : Finset BinaryIndex) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ), (∀ k, TagCondition I (b k).c) → (∀ i, TagCondition I (a i).c) →
    Tendsto (fun j => (adjoinIdentity 1 (fun k => (cMFieldPropertiesUltrafilterRec I j (b k).c).up (-(b k).h))
      (fun i => (cMFieldPropertiesUltrafilterRec I j (a i).c).up (a i).h) m).ex F 1) elimDistinct (𝓝 (r.N b a m))

open Classical in
def hend {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) : MvPolynomialMatrix (∀ i, Fin (n i)) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  hFinitePlaceIdentity := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim 0 fun i => !₂[ξ i * derivMemW j, 0]
  wt _ _ := 0
  finsuppStrictBound := -(derivMemW j / 2 * ∑ i, ξ i * Real.log (n i))

open Classical in
def recInlUltrafilterRec {A : Type} [Fintype A] (c : MvPolynomialMatrix A) (n : ℕ) (δ h : ℝ) : MvPolynomialMatrix A where
  L := Bool ⊕ Fin n × c.L
  X := Sum.rec (fun b => Bool.rec (Fin (n + 1)) (Fin (n + 1) → A) b) fun p => c.X p.2
  hFinitePlaceIdentity := Sum.rec (fun b => Bool.rec inferInstance inferInstance b) fun _ => inferInstance
  T ω z :=
    let i : Fin (n + 1) := z (.inl false)
    let top : Fin (n + 1) → A := z (.inl true)
    if top i = ω then ∏ p : Fin n, c.T (top (i.succAbove p)) fun l => z (.inr (p, l)) else 0
  d := Sum.elim (fun b => if b then !₂[0, h] else 0) fun p => c.d p.2 - !₂[0, δ]
  wt := Sum.rec (fun _ _ => 0) fun p => c.wt p.2
  finsuppStrictBound := n * c.finsuppStrictBound

def cMFieldProperties (F : Flat) (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (b ε : ℝ) (Ξ j : ℕ) : MvPolynomialMatrix (UniformDyadicSample I j) :=
  let τ := recInlUltrafilterRec ((cMFieldPropertiesUltrafilterRec I j x).evalIff (Ξ * (1 + ε))) ⌊Real.exp (Ξ ^ 2 * valuationBoundAevalIff I x ^ 2 / 2 - Ξ * b) / Ξ⌋₊ 1 ε
  τ.up (-τ.mvPolynomialIteFalseRify F)

structure FlatTendstoElimDistinctUltrafilter (F : Flat) (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : Prop where
  one : ∀ y ≥ (0 : ℝ), Tendsto (fun j => (evalEqZero 1 (MvPolynomialMatrix.sub_polynomial_matrix_congruence _) (cMFieldPropertiesUltrafilterRec I j (aevalIffEvalIff x y))).ex F 1) elimDistinct
    (𝓝 (Real.exp (y ^ 2 * valuationBoundAevalIff I x ^ 2 / 2)))
  two : ∀ y ≥ (0 : ℝ), ∀ β, Tendsto (fun j => (adjoinIdentity 1 (fun _ : Unit => MvPolynomialMatrix.sub_polynomial_matrix_congruence _)
      (fun o : Bool => if o then (cMFieldPropertiesUltrafilterRec I j (aevalIffEvalIff x y)).up β else MvPolynomialMatrix.sub_polynomial_matrix_congruence _) fun _ _ => 1).ex F 1) elimDistinct
    (𝓝 (expMax (y * valuationBoundAevalIff I x) β 0))

def isHomogeneousEqMatrix {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) : Ultrafilter (D × S) :=
  𝒟.bind fun m => 𝒱.map (Prod.mk m)

theorem filter_iff_ultrafilter_rec {D S : Type} {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {p : D × S → Prop} :
    (∀ᶠ z in (isHomogeneousEqMatrix 𝒟 𝒱 : Filter (D × S)), p z) ↔ ∀ᶠ m in (𝒟 : Filter D), ∀ᶠ σ in (𝒱 : Filter S), p (m, σ) :=
  Iff.rfl

end ArithmeticProofFramework.FlatRealization
