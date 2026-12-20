module

public import AbsoluteShtuka.Realization.Represent
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.Congr
@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem

variable (p : Nat.Primes)
abbrev specialFiber := canon.res p
def pack {X Y : Type} [Lattice X] [Lattice Y] [BoundedOrder X] [BoundedOrder Y] (e : X ≃o Y) :
    BoundedLatticeHom X Y where
  toFun := e
  map_sup' := e.map_sup
  map_inf' := e.map_inf
  map_bot' := e.map_bot
  map_top' := e.map_top

def send : (specialFiber p).M.toSubmoduleSystem.Hom (raw p) where
  app i _ := pack (toRows p i)
  app_map t U := Subtype.ext (full_image t U).symm
  app_comap t V := Subtype.ext (lift_preimage t V)

def back : (raw p).Hom (specialFiber p).M.toSubmoduleSystem where
  app i _ := pack (toRows p i).symm
  app_map := by
    intro i j _ _ t U
    apply (toRows p j).injective
    change toRows p j ((toRows p j).symm _) = (send p).app j (Sub.map t ((toRows p i).symm U))
    rw [OrderIso.apply_symm_apply,Hom.app_map]
    exact congrArg (Sub.map t) ((toRows p i).apply_symm_apply U).symm
  app_comap := by
    intro i j _ _ t V
    apply (toRows p i).injective
    change toRows p i ((toRows p i).symm _) = (send p).app i (Sub.comap t ((toRows p j).symm V))
    rw [OrderIso.apply_symm_apply,Hom.app_comap]
    exact congrArg (Sub.comap t) ((toRows p j).apply_symm_apply V).symm

theorem round {ι} [Fintype ι] (U : Subspace p ι) :
    (back p).app ι ((send p).app ι U) = U := (toRows p ι).symm_apply_apply U

theorem reverse_round {ι} [Fintype ι] (U : (raw p).Sub ι) :
    (send p).app ι ((back p).app ι U) = U := (toRows p ι).apply_symm_apply U

def measured : MeasuredSubmoduleSystem.{0} (AlgebraicClosureZMod p) where
  toSubmoduleSystem := raw p
  rel X Y := (specialFiber p).M.rel ((back p).app _ X) ((back p).app _ Y)
  rel_eq_zero_of_le h := (specialFiber p).M.rel_eq_zero_of_le ((back p).mono h)
  rel_inf X Y := by rw [Hom.app_identity, (specialFiber p).M.rel_inf]
  rel_add h k := (specialFiber p).M.rel_add ((back p).mono h) ((back p).mono k)
  rel_map t X Y := by rw [Hom.app_sup, Hom.app_map, Hom.app_comap, (specialFiber p).M.rel_map]

theorem rel_preserved {ι} [Fintype ι] (U V : Subspace p ι) :
    (measured p).rel ((send p).app ι U) ((send p).app ι V) = (specialFiber p).M.rel U V := by
  change (specialFiber p).M.rel ((back p).app _ _) ((back p).app _ _) = _
  rw [round,round]

def lattice : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod p) where
  toMeasuredSubmoduleSystem := measured p
  strict := by
    intro ι _ X Y h
    exact (toRows p ι).symm.le_iff_le.mp ((specialFiber p).M.strict h)
  complete := ArithmeticProofFramework.RelAddEdistTheory.app_filter_iff (N:=measured p) (specialFiber p).M.complete (send p)
    (fun _ _ => cover _ _) (fun _ _ => rel_preserved p)
  fin := by
    change (specialFiber p).M.rel ((back p).app Unit ⊤) ((back p).app Unit ⊥) ≠ _
    rw [Hom.app_eq_top, Hom.app_eq_bot]
    exact (specialFiber p).M.fin

theorem send_dim : SubAppCondition (M:=(specialFiber p).M) (N:=lattice p) (send p) := by
  intro ι _ U
  unfold rank
  change ((measured p).rel ((send p).app ι U) ⊥).toReal = _
  erw [← (send p).app_eq_bot (ι:=ι),rel_preserved]

def move (g : renamingGroup MixedAlphabetIndex) := (send p).comp (((specialFiber p).act.hom g).comp (back p))

theorem on_move (g : renamingGroup MixedAlphabetIndex) {ι : Type} [Fintype ι] (U : Subspace p ι) :
    (move p g).app ι ((send p).app ι U) = (send p).app ι (((specialFiber p).act.hom g).app ι U) := by
  change (send p).app ι (((specialFiber p).act.hom g).app ι ((back p).app ι ((send p).app ι U))) = _
  rw [round]

def rotations : Action (renamingGroup MixedAlphabetIndex) (raw p) where
  hom := move p
  one ι _ U := by
    rw [← reverse_round p U,on_move,(specialFiber p).act.one]
  mul g h ι _ U := by
    rw [← reverse_round p U,on_move,on_move,on_move,(specialFiber p).act.mul]

theorem invariant (g : renamingGroup MixedAlphabetIndex) (ι : Type) [Fintype ι] (X : (raw p).Sub ι) :
    rank (M:=lattice p) (((rotations p).hom g).app ι X) = rank (M:=lattice p) X := by
  change rank (M:=lattice p) ((move p g).app ι X) = _
  erw [← reverse_round p X,on_move,send_dim p ι,send_dim p ι,(specialFiber p).rank_act]

#print axioms send
#print axioms back
#print axioms lattice
#print axioms send_dim
#print axioms rotations
#print axioms invariant
end AbsoluteShtuka.Realization
