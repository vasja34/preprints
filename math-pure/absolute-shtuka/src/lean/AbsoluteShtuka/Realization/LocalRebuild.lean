module

public import AbsoluteShtuka.Realization.LocalAction

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization.Domain
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem
open AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull
set_option maxHeartbeats 2000000
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) {i : Type} [Fintype i]

def sp : A.M.Sub i →o (model ((A.pl p).T)).Sub i where
  toFun S := pack ((A.pl p).T) (A.realize p S) ((least ((A.pl p).T)).contains i (A.isPure_and_localRank_eq_rank p S).1.1)
  monotone' _ _ h := (A.realize p).monotone h

theorem pure_rank (S : A.M.Sub i) :
    (model ((A.pl p).T)).IsPure (sp A p S) ∧ (model ((A.pl p).T)).localRank (sp A p S) = rank S := by
  obtain ⟨⟨a,b,c⟩,r⟩ := A.isPure_and_localRank_eq_rank p S
  refine ⟨⟨a,b,fun t h => ?_⟩,?_⟩
  · apply inject ((A.pl p).T)
    change up ((A.pl p).T) (sp A p S) ⊓ up ((A.pl p).T) (scale ((A.pl p).T) t ((base ((A.pl p).T)).pow i)) = up ((A.pl p).T) (scale ((A.pl p).T) t (sp A p S))
    erw [basis,scale_up (A.pl p).T t (sp A p S) a]
    exact c t h
  · change (((A.pl p).T).rel (up ((A.pl p).T) (sp A p S)) (up ((A.pl p).T) (scale ((A.pl p).T) 1 ((base ((A.pl p).T)).pow i)))).toReal = _
    rw [basis]
    exact r

def chart : GeometryPlace (A.M.Sub Unit) :=
  GeometryPlace.placeOfRealization (model ((A.pl p).T)) A.mass (sp A p)
    (fun S => (pure_rank A p S).1) (fun S => (pure_rank A p S).2)

def restrict (A : ArithmeticGaussianGeometry) : ArithmeticGaussianGeometry where
  toGaussianGeometry := A.toGaussianGeometry
  prod := A.prod
  dense := A.dense
  pl := chart A
  B_pl_eq_univ _ := rfl
  map_smul_eq_scale_padicValInt := by
    intro l j _ _ X h q e
    apply inject (A.pl l).T
    erw [scale_up (A.pl l).T _ X h]
    exact A.map_smul_eq_scale_padicValInt l (up (A.pl l).T X) h q e
  realize p := sp A p
  realize_eq_pl _ _ := rfl
  isPure_and_localRank_eq_rank p := pure_rank A p
  realize_directSum p _ _ _ _ X Y := inject (A.pl p).T (A.realize_directSum p X Y)
  realize_inf_comap p _ _ _ _ t X Y := inject (A.pl p).T (A.realize_inf_comap p t X Y)
  map_realize_le p := A.map_realize_le p
  localAct p := motion (A.localAct p)
  localAct_realize l g _ _ S :=
    inject (A.pl l).T ((moves (A.localAct l) g (pure_rank A l S).1.1).trans (A.localAct_realize l g _ S))
  primeDefectBound := A.primeDefectBound
  res := A.res
  red := A.red
  rank_red := A.rank_red
  red_step_F := A.red_step_F
  red_act := A.red_act
  red_directSum := A.red_directSum
  map_red_le_and_rel_le := A.map_red_le_and_rel_le

theorem preserves (h : Generated A p) : Generated (restrict A) p := by
  let f : Arrow A (restrict A) p := Hom.idImpl _
  refine transports (f:=f) ?_ (fun _ _ x => ⟨x,rfl⟩) h
  exact ⟨fun _ _ _ => rfl,fun _ _ s => ⟨s,rfl⟩,fun x a => ⟨x,a,rfl⟩,
    fun g => ⟨g, fun _ _ _ => rfl⟩⟩

#print axioms pure_rank
#print axioms chart
#print axioms restrict
#print axioms preserves
end AbsoluteShtuka.Realization.Domain
