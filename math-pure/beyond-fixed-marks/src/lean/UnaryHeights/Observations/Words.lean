module

public import UnaryHeights.Finite.Notation
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.InstCompleteSpaceSub
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SMembership
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.ComapAtZero

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000

inductive Word : (i : Type) → [Fintype i] → Type 1 where
  | base (i : Type) [Fintype i] : Word i
  | seed {i : Type} [Fintype i] (n : ℕ) (e : Form i) : Word i
  | move {i : Type} [Fintype i] (r : ℚ) (x : Word i) : Word i
  | add {i k : Type} [Fintype i] [Fintype k] (t : Matrix k i ℤ)
      (x : Word i) (y : Word k) : Word k
  | cut {i k : Type} [Fintype i] [Fintype k] (t : Matrix k i ℤ)
      (x : Word i) (y : Word k) : Word i

namespace Word
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) {i k : Type} [Fintype i] [Fintype k]
def run : {j : Type} → [Fintype j] → Word j → (place A p).Sub j
  | _, _, @Word.base j fj => letI := fj; (place A p).o.pow j
  | _, _, @Word.seed _ fj n e => letI := fj; trunc A p n (ev A e)
  | _, _, @Word.move _ fj r x => letI := fj; (place A p).scale r (run x)
  | _, _, @Word.add _ _ f g t x y => letI := f; letI := g; (run x).map t ⊔ run y
  | _, _, @Word.cut _ _ f g t x y => letI := f; letI := g; run x ⊓ (run y).comap t

theorem lat (x : Word i) : x.run A p ∈ (place A p).L i := by
  induction x with
  | base j => exact (place A p).pow_mem j
  | seed n e => exact isom_mem n ((A.isPure_and_localRank_eq_rank p _).1.1)
  | move r _ h => exact h_s_tendsto_mem _ h
  | add t _ _ h k => exact (place A p).map_sup_mem _ _ h _ k
  | cut t _ _ h k => exact (place A p).inf_comap_mem _ _ h _ k

theorem marked (x : Word i) : x.run A p ∈ (place A p).C i := (place A p).L_le_C _ (x.lat A p)

def height (x : Word i) := (place A p).toLatticeSystem.logIndex (x.run A p)

theorem ground (i : Type) [Fintype i] : (base i).height A p = 0 := sub_self _

theorem offset (r : ℚ) (x : Word i) :
    (move r x).height A p = x.height A p - r * Fintype.card i := integral_identity_identity_range_gt_rel _ (x.lat A p)

theorem closed_form (n : ℕ) (e : Form i) :
    (seed n e).height A p = n * num A e - n * Fintype.card i := by
  let T := place A p
  let X := A.realize p (ev A e)
  have u : T.IsPure X := (A.isPure_and_localRank_eq_rank _ _).1
  have v := rel_identity_unit_translation (isom_mem n u.1) (h_s_tendsto_mem n (T.pow_mem i))
  have z : T.toLatticeSystem.logIndex (T.o.pow i) = 0 := sub_self _
  rw [sup_eq_left.mpr (show T.scale n (T.o.pow i) ≤ T.subInProof n X from le_sup_right),
    integral_identity_identity_range_gt_rel _ (T.pow_mem i),z, subInProof,T.rel_identity,← T.rel_inf,
    u.2.2 _ (Nat.cast_nonneg n),ZeroNeTopSupMemTheory.rel_eq_enn_real_is_pure u] at v
  have g : T.localRank X = num A e := (A.isPure_and_localRank_eq_rank _ _).2
  rw [g,ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ num A e from ENNReal.toReal_nonneg))] at v
  change T.toLatticeSystem.logIndex (X ⊔ T.scale n (T.o.pow i)) = _
  linarith

theorem conservation (t : Matrix k i ℤ) (x : Word i) (y : Word k) :
    (add t x y).height A p + (cut t x y).height A p = x.height A p + y.height A p := by
  let T := place A p
  let X := x.run A p
  let Y := y.run A p
  have h : T.rel (X.map t ⊔ Y) Y = T.rel X (X ⊓ Y.comap t) := by
    rw [T.rel_map,T.rel_inf]
  have z := congrArg ENNReal.toReal h
  have a : X.map t ⊔ Y ∈ T.L k := (add t x y).lat A p
  have c : X ⊓ Y.comap t ∈ T.L i := (cut t x y).lat A p
  rw [rel_identity_unit_translation a (y.lat A p),rel_identity_unit_translation (x.lat A p) c] at z
  change T.toLatticeSystem.logIndex ((X.map t ⊔ Y) ⊔ Y) - T.toLatticeSystem.logIndex Y =
      T.toLatticeSystem.logIndex (X ⊔ (X ⊓ Y.comap t)) - T.toLatticeSystem.logIndex (X ⊓ Y.comap t) at z
  rw [sup_assoc,sup_idem,sup_inf_self] at z
  change T.toLatticeSystem.logIndex (X.map t ⊔ Y) + T.toLatticeSystem.logIndex (X ⊓ Y.comap t) =
    T.toLatticeSystem.logIndex X + T.toLatticeSystem.logIndex Y
  linarith
end Word

end HeightTest
