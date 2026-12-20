module

public import AbsoluteShtuka.Realization.LocalModel

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization.LocalCore
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.IsCompleteCAT0
open AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull ArithmeticProofFramework.SubmoduleSystem
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

def small := narrow (least A p).toPair

def motion : (small A p).Action (renamingGroup MixedAlphabetIndex) where
  app := (A.localAct p).app
  mem := (least A p).action
  one X h := (A.localAct p).one X ((least A p).inside _ h)
  mul a b _ _ X h := (A.localAct p).mul a b X ((least A p).inside _ h)
  rel g _ _ X h Y k := (A.localAct p).rel g X ((least A p).inside _ h) Y ((least A p).inside _ k)
  o := (A.localAct p).o
  sup g _ _ X h Y k := (A.localAct p).sup g X ((least A p).inside _ h) Y ((least A p).inside _ k)
  map g _ _ _ _ t X h := (A.localAct p).map g t X ((least A p).inside _ h)
  inf_comap g _ _ _ _ t X h Y k :=
    (A.localAct p).inf_comap g t X ((least A p).inside _ h) Y ((least A p).inside _ k)
  directSum g _ _ _ _ X h Y k :=
    (A.localAct p).directSum g X ((least A p).inside _ h) Y ((least A p).inside _ k)
  scale g t _ _ X h := (A.localAct p).scale g t X ((least A p).inside _ h)

theorem is_pure {i} [Fintype i] (S : A.M.Sub i) : (small A p).IsPure (A.realize p S) :=
  ⟨(least A p).points S,(A.isPure_and_localRank_eq_rank p S).1.2⟩

def chart : GeometryPlace (A.M.Sub Unit) :=
  GeometryPlace.placeOfRealization (small A p) A.mass (A.realize p) (is_pure A p) (fun S => (A.isPure_and_localRank_eq_rank p S).2)

def shrink : ArithmeticGaussianGeometry where
  toGaussianGeometry := A.toGaussianGeometry
  prod := A.prod
  dense := A.dense
  pl := chart A
  B_pl_eq_univ _ := rfl
  map_smul_eq_scale_padicValInt p _ _ _ S h := A.map_smul_eq_scale_padicValInt p S ((least A p).inside _ h)
  realize := A.realize
  realize_eq_pl _ _ := rfl
  isPure_and_localRank_eq_rank p _ _ S := ⟨is_pure A p S,(A.isPure_and_localRank_eq_rank p S).2⟩
  realize_directSum := A.realize_directSum
  realize_inf_comap := A.realize_inf_comap
  map_realize_le := A.map_realize_le
  localAct := motion A
  localAct_realize := A.localAct_realize
  primeDefectBound := A.primeDefectBound
  res := A.res
  red := A.red
  rank_red := A.rank_red
  red_step_F := A.red_step_F
  red_act := A.red_act
  red_directSum := A.red_directSum
  map_red_le_and_rel_le := A.map_red_le_and_rel_le

theorem preserves (h : Generated A p) : Generated (shrink A) p := by
  let f : Arrow A (shrink A) p := Hom.idImpl _
  refine transports (f:=f) ?_ (fun _ _ x => ⟨x,rfl⟩) h
  exact ⟨fun _ _ _ => rfl,fun _ _ s => ⟨s,rfl⟩,fun x a => ⟨x,a,rfl⟩,
    fun g => ⟨g, fun _ _ _ => rfl⟩⟩

#print axioms motion
#print axioms chart
#print axioms shrink
#print axioms preserves
end AbsoluteShtuka.Realization.LocalCore
