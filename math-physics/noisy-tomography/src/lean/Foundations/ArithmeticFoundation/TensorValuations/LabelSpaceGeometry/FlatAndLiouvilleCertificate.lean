-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.LabelledTensor

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {V : Type} {X : V → Type}

abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

structure Flat extends TensorValuation EuclideanPlane where
  d_eq_dist : ∀ p q, toTensorValuation.d p q = dist p q

namespace Flat
variable (F : Flat)

instance : TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance

def IsPositivelyHomogeneous : Prop := ∀ (x : LabelledTensor EuclideanPlane) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x

noncomputable def vleft {V : Type} [Fintype V] (y : V → EuclideanPlane) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2

end Flat

def FlatConditionFlatAndLiouvilleCertificate (O : MemConstMaxMaxData) : Prop := ∃ F : Flat, F.DistLeAdd O

abbrev FlatConditionMemUnivCondition : Prop := FlatConditionFlatAndLiouvilleCertificate MemConstMaxMaxData.memUniv

def Flat.HasSAdicApproximations (F : Flat) (x : LabelledTensor EuclideanPlane) (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
      (∀ z, ∃ n : ℤ, tensorPower m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (labelledTensor (y p) x.y) ≤ s * m)) ∧
    ∀ z, |(tensorPower m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p

structure LiouvilleFlatCertificate where
  K : Set Flat
  closed : IsClosed K
  homogeneous : ∀ G ∈ K, G.IsPositivelyHomogeneous
  F : Flat
  mem : F ∈ K
  minimal : ∀ G ∈ K, G.PointwiseLE F.toTensorValuation → G = F
  liouville : ∀ (L : List (LabelledTensor EuclideanPlane)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
    ∀ (x : LabelledTensor EuclideanPlane) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.SupportBoxLogCardLE N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.HasSAdicApproximations x S s H (C * N) → v - κ * N ≤ max s 0

end ArithmeticProofFramework
