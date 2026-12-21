-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

structure ClosedSubmoduleSystem extends LatticeSystem.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (toSubmoduleSystem.Sub ι)
  L_le_C : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  map_mem_C : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  inf_comap_mem_C : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.comap t ∈ C ι
  directSum_mem_C : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.directSum T ∈ C (ι ⊕ κ)
  scale : ℝ → ∀ {ι : Type} [Fintype ι], toSubmoduleSystem.Sub ι → toSubmoduleSystem.Sub ι
  scale_mem_C : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, scale t S ∈ C ι
  scale_eq_shift_neg : ∀ t {ι} [Fintype ι] (A : L ι), scale t A.1 = (shift (-t) ι A).1
  scale_le : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, scale t S ≤ S
  scale_sup_scale : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, scale t S ⊔ scale φ (o.pow ι) = scale t (S ⊔ scale (φ - t) (o.pow ι))
  sup_scale_mem_L : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ scale φ (o.pow ι) ∈ L ι
  rel_eq_iSup_rel_sup_scale : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ scale φ (o.pow ι)) (T ⊔ scale φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → toSubmoduleSystem.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ scale n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ scale n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ =>
    rel A (scale (-φ) (o.pow ι)) + rel (scale φ (o.pow ι)) A) atTop (𝓝 0)

namespace ClosedSubmoduleSystem
variable (T : ClosedSubmoduleSystem) {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Sub (ι : Type) := T.toSubmoduleSystem.Sub ι
abbrev X := T.toLatticeSystem.X
def IsPure (S : T.toSubmoduleSystem.Sub ι) : Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.scale t (T.o.pow ι) = T.scale t S
def localRank (S : T.toSubmoduleSystem.Sub ι) : ℝ := (T.rel S (T.scale 1 (T.o.pow ι))).toReal
def comapDistinct (S S' : T.toSubmoduleSystem.Sub ι) : ℝ := (T.rel S S').toReal - (T.rel S' S).toReal
def subInProof (φ : ℝ) (S : T.Sub ι) : T.Sub ι := S ⊔ T.scale φ (T.o.pow ι)
def normLeN (S : T.Sub ι) (φ : ℝ) : ℝ := (T.rel S (T.scale φ (T.o.pow ι))).toReal
def SubConditionClosedSubmoduleSystem (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
def SubSubConditionCondition (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
def subClosedSubmoduleSystem (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.SubConditionClosedSubmoduleSystem s S then h.choose else ⊥
open Classical in
def subLatticeSystemsAndDegrees (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.SubSubConditionCondition s S then h.choose else ⊥
def pureHull (S : T.Sub ι) : T.Sub ι := T.subLatticeSystemsAndDegrees (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.scale (-t) S)
def SubmoduleSystemSubCondition (ℓ : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  SubmoduleSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.scale (padicValInt ℓ q) S
def SubmoduleSystemSubConditionClosedSubmoduleSystem : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  SubmoduleSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = S

end ClosedSubmoduleSystem

end ArithmeticProofFramework
