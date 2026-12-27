module

public import LocalHilbert.Sites
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SubCarrier

/-! The common cut is formed over the rationals. Each reading then uses
one prime. Both integrals below are real integrals, not sampling rules. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical
variable (A : ArithmeticGaussianGeometry)
open MeasureTheory
variable (p : Nat.Primes)

def layer (U : A.M.Sub Unit) :=
  ((A.pl p).T.rel (A.realize p U) ((A.pl p).T.scale 1 ((A.pl p).T.o.pow Unit))).toReal

theorem finite_layer (U : A.M.Sub Unit) :
    (A.pl p).T.rel (A.realize p U) ((A.pl p).T.scale 1 ((A.pl p).T.o.pow Unit)) ≠ ∞ :=
  InfAssocFromRowsTheory.rel_scale_ne_top (A.isPure_and_localRank_eq_rank p U).1.1 1

theorem layer_rank (U : A.M.Sub Unit) :
    layer A p U = FiniteMassSubmoduleSystem.rank (M:=A.M) U :=
  (A.isPure_and_localRank_eq_rank p U).2

def defect (x y : A.M.F) (r : ℝ) :=
  ∫ a : ℝ, layer A p (x.step a) - layer A p (x.step a ⊓ y.step (a-r))

def intrinsic (x y : A.M.F) :=
  Real.sqrt (2 * ∫ r in Set.Ioi (0:ℝ), defect A p x y r + defect A p y x r)

theorem intrinsic_eq (x y : A.M.F) : intrinsic A p x y = dist x y := by
  unfold intrinsic defect
  simp_rw [layer_rank]
  exact (L2Filtration.dist_eq_ioi x y).symm

theorem same (q : Nat.Primes) (x y : A.M.F) :
    intrinsic A p x y = intrinsic A q x y := by rw [intrinsic_eq,intrinsic_eq]

theorem separated (x y : A.M.F) : intrinsic A p x y = 0 ↔ x = y := by
  rw [intrinsic_eq,dist_eq_zero]

theorem quadrant (x y : A.M.F) (s t : ℝ) :
    (x.jointRankMeasure y).real (Set.Ici s ×ˢ Set.Ici t) =
      layer A p (x.step s ⊓ y.step t) := by
  rw [layer_rank]
  exact (L2Filtration.exists_joint_rank_measure x y).choose_spec.2 s t

def dot (x y : A.M.F) :=
  (intrinsic A p x 0 ^ 2 + intrinsic A p y 0 ^ 2 - intrinsic A p x y ^ 2) / 2

theorem dot_eq (x y : A.M.F) : dot A p x y = conePairing x y := by
  simp only [dot,intrinsic_eq,conePairing,radius]

end LocalHilbert
