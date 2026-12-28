-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

def IsL2Filtration.toL2Filtration {L : Type*} [CompleteRankLattice L] {f : ℝ → L} (h : IsL2Filtration f) : L2Filtration L := L2Filtration.ofIsL2Filtration f h
@[simp] theorem IsL2Filtration.step_eq_app {L : Type*} [CompleteRankLattice L] {f : ℝ → L} (h : IsL2Filtration f) (a : ℝ) : h.toL2Filtration.step a = f a := rfl

namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

open Classical in
def piSubspace {J : Type} [Fintype J] (A : J → M.Sub Unit) : M.Sub J :=
  ⨅ j, (A j).comap fun (_ : Unit) i => if i = j then 1 else 0
def IsIntegerStepWithin (z : M.F) (R : ℕ) : Prop :=
  (∀ a, z.step a = z.step (⌈a⌉ : ℤ)) ∧ z.step (-R) = ⊤ ∧ z.step (R + 1) = ⊥
def roundedTruncation (R : ℕ) (z : M.F) : M.F := (z.truncate R).discretize 1 0 one_pos

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
def rowPolynomial (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : A[X] := C (g i 0) * X + C (g i 1)
def symPowMatrix (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A := fun i j =>
  (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j)).coeff i
def monomialRow (p : A × A) (e : ℕ) : Matrix Unit (Fin e) A := fun _ i => p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i)
def polyMulMatrix (q : A[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A := fun r i => (q * X ^ (i : ℕ)).coeff r
def linearMulMatrix (α β : A) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) A := fun i j =>
  (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0
def trunc (A : Type) [CommRing A] (q e : ℕ) : Matrix (Fin q) (Fin e) A := fun i j => if (i : ℕ) = j then 1 else 0
def coordImpl (A : Type) [CommRing A] (e i : ℕ) : Matrix Unit (Fin e) A := fun _ j => if (j : ℕ) = i then 1 else 0
end Ring
def onePointMatrix (g : Matrix (Fin 2) (Fin 2) K) : K × K := (-g 0 1, g 0 0)
def toZeroMatrix (s : OnePoint K) : Matrix (Fin 2) (Fin 2) K := s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]
def homogeneousCoords (s : OnePoint K) : K × K := s.elim (1, 0) fun a => (a, 1)

def matrixFrobenius (g : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin e) K := trunc K q e * (symPowMatrix g e)⁻¹

structure Frobenius (K : Type) [Field K] where
  q : ℕ
  q_pos : 0 < q
  φ : K ≃+* K
  apply_eq_pow : ∀ x, φ x = x ^ q
  poly : ∀ s, (X - C s) ^ q = X ^ q - C (φ s)
namespace Frobenius
def ackMembership (K : Type) [Field K] : Frobenius K := ⟨1, one_pos, RingEquiv.refl K, by simp, by simp⟩
def ofPerfectRing (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] : Frobenius K :=
  ⟨p, (Fact.out : p.Prime).pos, frobeniusEquiv K p, fun _ => rfl, fun s => by
    rw [sub_pow_char, ← C_pow]; rfl⟩
variable (Λ : Frobenius K)
def Q (f : ℕ) : ℝ≥0 := (Λ.q ^ f : ℕ)
def up (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ^[f]
def down (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ.symm^[f]
theorem star_pos (f : ℕ) : 0 < Λ.Q f := by
  unfold Q; exact_mod_cast pow_pos Λ.q_pos f
@[simp] theorem ack_membership_eq_one (f : ℕ) : (ackMembership K).Q f = 1 := by simp [Q, ackMembership]
end Frobenius

end BinaryForms
end ArithmeticProofFramework
