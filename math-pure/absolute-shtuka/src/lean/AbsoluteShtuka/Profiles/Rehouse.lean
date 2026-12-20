module

public import AbsoluteShtuka.Profiles.WindowAction

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem AbsoluteShtuka.Realization
open scoped ENNReal
set_option maxHeartbeats 2400000
abbrev Family (A : ArithmeticGaussianGeometry) := ∀ p : Nat.Primes, Window (A.pl p).T p
namespace Family
variable {A : ArithmeticGaussianGeometry} (F : Family A) (p : Nat.Primes) {i j : Type} [Fintype i] [Fintype j]

theorem member (p : Nat.Primes) (X : A.M.Sub i) :
    A.realize p X ∈ (A.pl p).T.C i := (A.isPure_and_localRank_eq_rank _ _).1.1

def sp : A.M.Sub i →o (F p).model.Sub i where
  toFun X := (F p).app (A.realize p X)
  monotone' _ _ h := ((F p).order (member _ _) (member _ _)).mpr ((A.realize p).monotone h)

theorem clean (X : A.M.Sub i) : (F p).model.IsPure (sp F p X) ∧
    (F p).model.localRank (sp F p X) = FiniteMassSubmoduleSystem.rank X :=
  ⟨(F p).pure (A.isPure_and_localRank_eq_rank p X).1,((F p).rank (member p X)).trans (A.isPure_and_localRank_eq_rank p X).2⟩

def chart : GeometryPlace (A.M.Sub Unit) :=
  GeometryPlace.placeOfRealization (F p).model A.mass (sp F p) (fun S => (clean F p S).1) (fun S => (clean F p S).2)

theorem charge (X Y : A.M.Sub i) (v : i → ℤ) :
    (F p).model.rel (sp F p X) (sp F p Y ⊔ Sub.columnImage v (F p).model.o) =
      (A.pl p).T.rel (A.realize p X) (A.realize p Y ⊔ Sub.columnImage v (A.pl p).T.o) := by
  let t : Matrix i Unit ℤ := Matrix.of fun a _ => v a
  let w := F p
  change w.D.rel (w.app (A.realize p X)) (w.app (A.realize p Y) ⊔ (w.app (A.pl p).T.o).map t) = _
  rw [← w.image t (Window.oc _),← w.join (member p Y) ((A.pl p).T.map_mem_C t _ (Window.oc _))]
  exact w.index (member p X) (((A.pl p).T.C i).sup_mem (member p Y) ((A.pl p).T.map_mem_C t _ (Window.oc _)))

theorem defect (t : Matrix j i ℤ) (X : A.M.Sub i) :
    (F p).model.rel (sp F p (X.map (intMatrixCast ℚ t))) ((sp F p X).map t) =
      (A.pl p).T.rel (A.realize p (X.map (intMatrixCast ℚ t))) ((A.realize p X).map t) := by
  let w := F p
  change w.D.rel (w.app _) ((w.app (A.realize p X)).map t) = _
  rw [← w.image t (member p X)]
  exact w.index (member p _) ((A.pl p).T.map_mem_C _ _ (member p X))

def rehouse : ArithmeticGaussianGeometry where
  toGaussianGeometry := A.toGaussianGeometry
  prod := A.prod
  dense := A.dense
  pl := chart F
  B_pl_eq_univ _ := rfl
  map_smul_eq_scale_padicValInt := by
    rintro l j _ _ _ ⟨X,x,rfl⟩ q e
    exact ((F l).image _ x).symm.trans ((congrArg (F l).app (A.map_smul_eq_scale_padicValInt l X x q e)).trans
      ((F l).at_scale _ x).symm)
  realize l := sp F l
  realize_eq_pl _ _ := rfl
  isPure_and_localRank_eq_rank l _ _ := clean F l
  realize_directSum l _ _ _ _ X Y := (congrArg (F l).app (A.realize_directSum l X Y)).trans
    ((F l).direct (member _ _) (member _ _))
  realize_inf_comap l _ _ _ _ t X Y := (congrArg (F l).app (A.realize_inf_comap l t X Y)).trans
    ((F l).pull t (member _ _) (member _ _))
  map_realize_le := by
    intro l i j _ _ t X
    exact ((F l).image t (member l X)).symm.le.trans
      (((F l).order ((A.pl l).T.map_mem_C _ _ (member l X)) (member _ _)).mpr (A.map_realize_le l t X))
  localAct l := (F l).action (A.localAct l)
  localAct_realize l g _ _ X := ((F l).moves (A.localAct l) g (member l X)).trans
    (congrArg (F l).app (A.localAct_realize l g _ X))
  primeDefectBound := by
    intro i _ _ n U v S h a b c
    obtain ⟨m,hm,l⟩ := A.primeDefectBound n U v S h a b c
    refine ⟨m,hm,le_trans (le_of_eq ?_) l⟩
    refine tsum_congr fun p => congrArg (_ * ·) ?_
    exact Finset.sum_congr rfl fun j _ => charge F p _ _ _
  res := A.res
  red := A.red
  rank_red := A.rank_red
  red_step_F := A.red_step_F
  red_act := A.red_act
  red_directSum := A.red_directSum
  map_red_le_and_rel_le l _ _ _ _ t X := ⟨(A.map_red_le_and_rel_le l t X).1,(A.map_red_le_and_rel_le l t X).2.trans (defect F l t X).ge⟩

#print axioms clean
#print axioms charge
#print axioms defect
#print axioms rehouse
end Family
end AbsoluteShtuka.Profiles
