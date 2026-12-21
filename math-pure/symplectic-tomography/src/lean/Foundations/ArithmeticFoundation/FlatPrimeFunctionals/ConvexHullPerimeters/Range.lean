-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} [Fintype V]

def cosSin (θ : ℝ) (p : EuclideanPlane) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def value_eq_zero_range (K : Set EuclideanPlane) (θ : ℝ) : ℝ := sSup (cosSin θ '' K)

def sinInProof (K : Set EuclideanPlane) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, value_eq_zero_range K θ) / 2

def rangeEuclideanPlane (y : V → EuclideanPlane) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, value_eq_zero_range (Set.range y) θ) / 2

def rangeConvexHullPerimeters (y : V → EuclideanPlane) : ℝ := (∫ θ in Real.pi..2 * Real.pi, value_eq_zero_range (Set.range y) θ) / 2

end ArithmeticProofFramework.FlatRealization
