module

public import LocalHilbert.Recognition

/-! The normal factor is a metric space. No addition law on it is assumed. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical

namespace SignedAxes
variable {ι X : Type} [DecidableEq ι] [Fintype ι] [MetricSpace X]
  [RadialMetricAction X] [IsCompleteCAT0 X]
variable (F : SignedAxes ι X) {x y : X}
abbrev Coord (ι : Type) [Fintype ι] := EuclideanSpace ℝ ι

def Normal (x : X) := balances F x ∧ coefficients F x = 0
theorem mates (a : Coord ι) : F.embed a ⊞₂ F.embed (-a) = 0 := by
  rw [← (F.operations a _).1,add_neg_cancel,F.origin]

theorem stable (a : Coord ι) : balances F (F.embed a) :=
  fun i => F.compatible i _ _

theorem along (h : balances F x) (a : Coord ι) :
    IdealIndRenameBindData (F.embed a) (F.embed (-a)) x := by
  rw [IdealIndRenameBindData,mixed h,mixed h]
  simp

theorem add_compatible (h : balances F x) (a : Coord ι) :
    balances F (x ⊞₂ F.embed a) :=
  fun i => (IdealIndRenameBindData.box (F.opposite i) (h i) (stable F a i))

theorem read_shift (h : balances F x) (a : Coord ι) :
    coefficients F (x ⊞₂ F.embed a) = coefficients F x + a := by
  ext i
  change conePairing (x ⊞₂ F.embed a) (F.pos i) = conePairing x (F.pos i) + a i
  rw [matrix_identity,IdealIndRenameBindData.matrix_identity_shift_is_compl (F.opposite i) (h i) (stable F a i),
    matrix_identity (F.pos i) x,matrix_identity (F.pos i),F.readback]

theorem decompose (h : balances F x) :
    ∃ z, Normal F z ∧ z ⊞₂ F.embed (coefficients F x) = x := by
  refine ⟨x ⊞₂ F.embed (-(coefficients F x)),⟨add_compatible F h _,?_⟩,?_⟩
  · rw [read_shift F h,add_neg_cancel]
  · simpa only [neg_neg] using (along F h (-(coefficients F x))).equiv_eq_zero (mates F _)

theorem null (h : Normal F x) (a : Coord ι) :
    conePairing x (F.embed a) = 0 := by
  rw [mixed h.1,h.2]
  simp

theorem product (hx : Normal F x) (hy : Normal F y) (a b : Coord ι) :
    dist (x ⊞₂ F.embed a) (y ⊞₂ F.embed b) ^ 2 = dist x y ^ 2 + dist a b ^ 2 := by
  rw [← F.isometry.dist_eq a b,integrable_on_eq_ioi,integrable_on_eq_ioi x y,integrable_on_eq_ioi (F.embed a),
    pow_eq_matrix,pow_eq_matrix,null F hx,null F hy,
    IdealIndRenameBindData.matrix_bound (mates F b) (along F hy.1 _) (along F (add_compatible F hx.1 a) _),
    matrix_identity _ y,IdealIndRenameBindData.matrix_bound (mates F a) (along F hx.1 _) (along F hy.1 _),
    matrix_identity _ (F.embed b),IdealIndRenameBindData.matrix_bound (mates F a) (along F hx.1 _) (along F (stable F b) _),
    null F hy,matrix_identity (F.embed b) x,null F hx,matrix_identity y x,matrix_identity (F.embed b) (F.embed a)]
  ring

theorem unique (hx : Normal F x) (hy : Normal F y) (a b : Coord ι)
    (h : x ⊞₂ F.embed a = y ⊞₂ F.embed b) : x = y ∧ a = b := by
  have e := product F hx hy a b
  rw [h,dist_self] at e
  constructor
  · exact eq_of_dist_eq_zero (by nlinarith [sq_nonneg (dist a b)])
  · exact eq_of_dist_eq_zero (by nlinarith [sq_nonneg (dist x y)])


end SignedAxes
end LocalHilbert
