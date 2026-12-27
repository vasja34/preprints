-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OrderOnSubmodules

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure MeasuredSubmoduleSystem (R : Type) [CommRing R] extends SubmoduleSystem.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], toSubmoduleSystem.Sub ι → toSubmoduleSystem.Sub ι → ℝ≥0∞
  rel_eq_zero_of_le : ∀ {ι} [Fintype ι] {A B : toSubmoduleSystem.Sub ι}, A ≤ B → rel A B = 0
  rel_inf : ∀ {ι} [Fintype ι] (A B : toSubmoduleSystem.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : toSubmoduleSystem.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : toSubmoduleSystem.Sub ι) (B : toSubmoduleSystem.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.comap t)

structure MeasuredSubmoduleSystem.IsComplete {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.toSubmoduleSystem.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.toSubmoduleSystem.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

structure CompleteMeasuredSubmoduleSystem (R : Type) [CommRing R] extends MeasuredSubmoduleSystem.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : toSubmoduleSystem.Sub ι}, rel A B = 0 → A ≤ B
  complete : toMeasuredSubmoduleSystem.IsComplete

structure FiniteMassSubmoduleSystem (R : Type) [CommRing R] extends CompleteMeasuredSubmoduleSystem.{u} R where
  fin : rel (⊤ : toSubmoduleSystem.Sub Unit) ⊥ ≠ ∞

structure SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem {R : Type} [CommRing R] (M : SubmoduleSystem.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where
  rel_eq_zero : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0
  hRelIdentity : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.comap t)
@[reducible] def MeasuredSubmoduleSystem.subringLinearMap {R : Type} [CommRing R] (M : SubmoduleSystem.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem M rel) : MeasuredSubmoduleSystem.{u} R where
  toSubmoduleSystem := M
  rel := rel
  rel_eq_zero_of_le := h.rel_eq_zero
  rel_inf := h.hRelIdentity
  rel_add := h.rel_add
  rel_map := h.rel_map
structure StrictSubRelRelMapDataMeasuredSubmoduleSystem {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) : Prop where
  strict : ∀ {ι} [Fintype ι] {A B : M.toSubmoduleSystem.Sub ι}, M.rel A B = 0 → A ≤ B
  complete : M.IsComplete
  fin : M.rel (⊤ : M.toSubmoduleSystem.Sub Unit) ⊥ ≠ ∞
@[reducible] def FiniteMassSubmoduleSystem.subringLinearMap {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) (h : StrictSubRelRelMapDataMeasuredSubmoduleSystem M) : FiniteMassSubmoduleSystem.{u} R where
  toMeasuredSubmoduleSystem := M
  strict := h.strict
  complete := h.complete
  fin := h.fin

end ArithmeticProofFramework
