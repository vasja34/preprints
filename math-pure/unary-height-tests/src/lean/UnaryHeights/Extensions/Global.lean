module

public import UnaryHeights.Extensions.Local

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Modify
variable (A : ArithmeticGaussianGeometry) (w : Atlas A) (p : Nat.Primes) {i k : Type} [Fintype i] [Fintype k]

def raw : ArithmeticGaussianGeometry where
  toGaussianGeometry := A.toGaussianGeometry
  prod := A.prod
  dense := A.dense
  pl := chart A w
  B_pl_eq_univ _ := rfl
  map_smul_eq_scale_padicValInt l := (F A w l).typical (A.subgroup_equiv_prod l)
  realize l := sp A w l
  realize_eq_pl _ _ := rfl
  isPure_and_localRank_eq_rank l _ _ S := pure A w l S
  realize_directSum l _ _ _ _ X Y := (congrArg (F A w l).j (A.realize_directSum l X Y)).trans
    ((F A w l).direct (cl A l X) (cl A l Y))
  realize_inf_comap l _ _ _ _ t X Y := (congrArg (F A w l).j (A.realize_inf_comap l t X Y)).trans
    ((F A w l).pull t (cl A l X) (cl A l Y))
  map_realize_le l _ _ _ _ t X := (matrix A w l t X).1
  localAct l := (F A w l).action (A.localAct l)
  localAct_realize l g _ _ X := ((F A w l).move_j (A.localAct l) g (cl A l X)).trans
    (congrArg (F A w l).j (A.localAct_realize l g _ X))
  primeDefectBound := by
    intro ρ _ _ n U v S u z add e
    obtain ⟨m,r,h⟩ := A.primeDefectBound n U v S u z add e
    refine ⟨m,r,le_trans (le_of_eq ?_) h⟩
    exact tsum_congr fun l => congrArg (ENNReal.ofReal (Real.log l) * ·)
      (Finset.sum_congr rfl fun j _ => price A w l (S (j+1)) (S j) (fun d => v d j))
  res := A.res
  red := A.red
  rank_red := A.rank_red
  red_step_F := A.red_step_F
  red_act := A.red_act
  red_directSum := A.red_directSum
  map_red_le_and_rel_le l _ _ _ _ t X :=
    ⟨(A.map_red_le_and_rel_le l t X).1,(A.map_red_le_and_rel_le l t X).2.trans_eq (matrix A w l t X).2.symm⟩

open RankConstruction RankConstruction.Hull RankComparison MarkedSystem

theorem generates (h : Generated A p) : Generated (raw A w) p := by
  let f : RankConstruction.Hull.Arrow A (raw A w) p := Hom.idImpl _
  refine transports (f:=f) ?_ (fun _ _ x => ⟨x,rfl⟩) h
  exact ⟨fun _ _ _ => rfl,fun _ _ s => ⟨s,rfl⟩,fun x a => ⟨x,a,rfl⟩,
    fun g => ⟨g, fun _ _ _ => rfl⟩⟩

theorem certified (h : Certified A) : Certified (raw A w) :=
  ⟨IntegralRealization.check_laws _,⟨h.2.1.1,fun l => generated_core
    (generates A w l (h.2.2 l).2.1) (h.2.2 l).1⟩,fun l =>
    ⟨(h.2.2 l).1,generates A w l (h.2.2 l).2.1,(h.2.2 l).2.2.1,IntegralRealization.lift_unique _ l⟩⟩

def reduced := Domain.reduce (raw A w)

theorem minimal (h : Certified A) : MinimalSystems.Minimal (reduced A w) :=
  MinimalSystems.invariant (certified A w h)

theorem reads (q : Nat.Primes) :
    ker (place (reduced A w) p).toMeasuredSubmoduleSystem q = ker (w.N p).toMeasuredSubmoduleSystem q ∧
    defect (place (reduced A w) p).toMeasuredSubmoduleSystem q = defect (w.N p).toMeasuredSubmoduleSystem q := by
  let B := raw A w
  let C := reduced A w
  let f : MinimalSystems.MapAt C B p := MinimalSystems.inclusion B p
  have g := prices f (place C p).rel (place B p).rel (MinimalSystems.canonical B |>.2 p |>.2.1) q
  exact ⟨g.1.symm,g.2.symm⟩

end Modify
end LocalExtensions
