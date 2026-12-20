module

public import AbsoluteShtuka.Results.Statement
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathNorm
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.Isomorphic
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub

@[expose] public section


/-!
Explicit normalization of the indicator path, finiteness of all three
readings, and boundary cases of the common product inequality.
-/
noncomputable section
open scoped ENNReal BigOperators

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
namespace AbsoluteShtuka

/-- A binary coordinate of unit duration has variance log 2. -/
theorem path_variance : path.norm ^ 2 = Real.log 2 := by
  classical
  let I : Finset MixedAlphabetIndex := {coordinate}
  let D := (i : I) → Fin (CoordinateAlphabet.size (i : MixedAlphabetIndex))
  have hh : (coordinatePartition I).IsSupportedOn I := le_rfl
  rw [(PartitionPath.zero_le_one_move hh).norm_eq_valuation_bound, (PartitionPath.entropy_pairing_of_le hh le_rfl).2]
  have two : Fintype.card D = 2 := by
    unfold D
    rw [Fintype.card_pi]
    simp [I, coordinate]
    rfl
  have same (a b : D) : coordinatePartition I (extendByZero I a) (extendByZero I b) ↔ a = b := by
    refine ⟨fun h => ?_, fun e => by subst b; rfl⟩
    change (fun n : I => extendByZero I a n) = (fun n : I => extendByZero I b n) at h
    funext n
    simpa [extendByZero, n.property] using congrFun h n
  have cls (a : D) : (Finset.univ.filter fun b : D => coordinatePartition I (extendByZero I a) (extendByZero I b)) = {a} := by
    ext b
    simp [same, eq_comm]
  rw [partitionEntropy]
  refine Eq.trans (b := Finset.univ.expect (fun _ : D => Real.log 2)) ?_ (by simp)
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [cls, Finset.dens, Finset.card_singleton, two]
  simp [Real.log_inv]

open ArithmeticProofFramework.FiniteMassSubmoduleSystem

/-- In each use of the real conversion, the directed index is finite. -/
theorem finite_indices (A : ArithmeticGaussianGeometry) (p : Nat.Primes) {I : Type} [Fintype I]
    (S : A.M.Sub I) :
    A.M.rel S ⊥ ≠ ∞ ∧
    (A.pl p).T.rel (A.realize p S) ((A.pl p).T.scale 1 ((A.pl p).T.o.pow I)) ≠ ∞ ∧
    (A.res p).M.rel (A.red p S) ⊥ ≠ ∞ :=
  ⟨rel_distinct (M := A.M) S ⊥, ClosedSubmoduleSystem.rel_scale_ne_top (T := (A.pl p).T)
    (S := A.realize p S) (A.isPure_and_localRank_eq_rank p S).1.1 1, rel_distinct (M := (A.res p).M) _ _⟩

namespace Transport
variable {J L : Type} [Fintype J] [Fintype L] {v : Matrix J L ℤ}
  {d : J → ℝ} {e : L → ℝ} {w : Matrix J L ℝ}

/-- A zero column can add no numerical mass. -/
theorem empty_column (h : AbsoluteShtuka.Laws.Transport v d e w) (i : L) (hz : ∀ j, v j i = 0) :
    e i = 0 := by
  rw [← h.2.2.2 i]
  exact Finset.sum_eq_zero fun j _ => h.2.1 j i (hz j)

/-- A row already at full mass has no positive weight to spend. -/
theorem full_row (h : AbsoluteShtuka.Laws.Transport v d e w) (j : J) (hd : d j = 1) (i : L) :
    w j i = 0 := by
  apply le_antisymm _ (h.1 j i)
  calc
    w j i ≤ ∑ k, w j k := Finset.single_le_sum (fun k _ => h.1 j k) (Finset.mem_univ i)
    _ = 0 := by rw [h.2.2.1 j, hd, sub_self]

/-- A transport problem with no columns can start only at full mass. -/
theorem no_columns [IsEmpty L] (h : AbsoluteShtuka.Laws.Transport v d e w) (j : J) : d j = 1 := by
  have t := h.2.2.1 j
  rw [Finset.sum_of_isEmpty] at t
  exact (sub_eq_zero.mp t.symm).symm

theorem zero_entropy (h : AbsoluteShtuka.Laws.Transport v d e w) (hd : ∀ j, d j = 1) :
    AbsoluteShtuka.Laws.entropyCost v d w = 0 := by
  have hw : ∀ j i, w j i = 0 := fun j => full_row h j (hd j)
  simp [AbsoluteShtuka.Laws.entropyCost, hw, hd]
end Transport

end AbsoluteShtuka
