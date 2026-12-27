module

public import SmithEntropy.DiagonalStage
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.YIdentity

@[expose] public section
noncomputable section

/-! Opposite Gaussian filtrations of a finite block have complementary half-rank steps at zero. -/

namespace SmithEntropy.ArithmeticTest

open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Laws
open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev up (I : Support) : Path := PartitionPath.F (coordinatePartition I)
abbrev down (I : Support) : Path := PartitionPath.negativeStep ⊤ I

theorem up_finite (I : Support) : (up I).IsFinitelySupportedFiltration :=
  ⟨I,PartitionPath.zero_le_one_move le_rfl⟩

theorem down_finite (I : Support) : (down I).IsFinitelySupportedFiltration :=
  ⟨I,PartitionPath.submodule_condition_block_copies le_top⟩

def bit : Support := {(0,0)}

theorem binary_active : up bit ≠ PartitionPath.zero := by
  intro eq
  have e : coordinatePartition bit = ⊤ := by
    simpa [up,PartitionPath.zero,PartitionPath.F,one_pos.not_ge] using congrFun eq 1
  let a : SampleSpace MixedAlphabetIndex := fun j => ⟨0, Nat.zero_lt_succ _⟩
  let b : SampleSpace MixedAlphabetIndex := fun j => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
  have v : coordinatePartition bit a b := by rw [e]; trivial
  have h : a (0,0) = b (0,0) :=
    congrFun (show (fun n : bit => a n) = (fun n : bit => b n) from v) ⟨(0,0),Finset.mem_singleton_self _⟩
  exact one_ne_zero (congrArg Fin.val h.symm : (1:ℕ) = 0)

variable (A : GaussianGeometry ℚ) (I : Support)

theorem law :
    (A.F (up I)).rankMeasure = (gaussianReal 0 1).map (fun z => (up I).norm * z) := by
  apply L2Filtration.measure_ext_of_ici_eq
  intro t
  rw [SubmoduleZModConditionYIdentity.gaussian_real_identity_y_identity, sub_card_eq,
      A.step_eq_norm (up_finite I)]

theorem complementary (live : up I ≠ PartitionPath.zero) :
    IsCompl ((A.F (up I)).step 0) ((A.F (down I)).step 0) := by
  have hn : (A.F (up I)).rankMeasure {0} = 0 := by
    rw [law,SubmoduleZModConditionYIdentity.gaussian_real_eq_zero
      (mt (up_finite I).norm_eq_zero_iff.mp live)]
  have h := (A.valuation_bound_gaussian_geometry I).is_compl_linear_map hn
  rw [neg_zero] at h
  exact h

theorem same_law : (A.F (down I)).rankMeasure = (A.F (up I)).rankMeasure := by
  have opp : (A.F (down I)).rankMeasure =
      (A.F (up I)).rankMeasure.map Neg.neg :=
    (A.valuation_bound_gaussian_geometry I).cast_gt_ne_sec
  rw [opp,law,gaussianReal_map_const_mul,gaussianReal_map_neg, mul_zero,neg_zero]

theorem halves (live : up I ≠ PartitionPath.zero) :
    rank (M := A.M) ((A.F (up I)).step 0) = 1/2 ∧
    rank (M := A.M) ((A.F (down I)).step 0) = 1/2 := by
  have c := complementary A I live
  have h := rank_sup_add_rank_inf (M := A.M) ((A.F (up I)).step 0) ((A.F (down I)).step 0)
  rw [c.sup_eq_top,c.inf_eq_bot,FiniteMassSubmoduleSystem.rank_bot,rank_top_eq_card_mul_mass,A.mass] at h
  simp only [Fintype.card_unit,Nat.cast_one,mul_one,add_zero] at h
  have e : rank (M := A.M) ((A.F (up I)).step 0) =
      rank (M := A.M) ((A.F (down I)).step 0) := by
    rw [← sub_card_eq,← sub_card_eq,← L2Filtration.rank_measure_ici_eq_val_step,
      ← L2Filtration.rank_measure_ici_eq_val_step,same_law]
  constructor <;> linarith

end SmithEntropy.ArithmeticTest
