module

public import UnaryHeights.Minimality.Equalizer

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem MarkedSystem MarkedSystem.LocalCore Filter
open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {f g : MapAt A B p}
set_option maxHeartbeats 1700000

def Agreement (f g : MapAt A B p) :=
  ∀ i [Fintype i] (S : A.M.Sub i), f.app i (A.realize p S) = g.app i (A.realize p S)

def equalizer (a : Respects A B p f) (b : Respects A B p g) (same : Agreement f g) :
    Allowed A p where
  lat i _ := cut f g ((place A p).L i)
  cl i _ := cut f g ((place A p).C i)
  small _ _ _ h := h.1
  inside _ _ _ h := h.1
  sub i _ _ h := ⟨(ambient A p).sub i h.1,h.2⟩
  basic i _ := ⟨(ambient A p).basic i,(base a i).trans (base b i).symm⟩
  inv t X x Y y := ⟨(ambient A p).inv t X x.1 Y y.1,
    (eq_ops f g).inf x.2 ((eq_ops f g).comap t y.2)⟩
  add t X x Y y := ⟨(ambient A p).add t X x.1 Y y.1,
    (eq_ops f g).sup ((eq_ops f g).map t x.2) y.2⟩
  split t s e := ⟨fun X h => ⟨((ambient A p).split t s e).1 X h.1,(eq_ops f g).map t h.2⟩,
    fun Y h => ⟨((ambient A p).split t s e).2 Y h.1,(eq_ops f g).comap s h.2⟩⟩
  sum X x Y y := ⟨(ambient A p).sum X x.1 Y y.1,diag x.2 y.2⟩
  closed X Y h t := ⟨(ambient A p).closed X Y (fun n => (h n).1) t,
    (eq_closed a b _).mem_of_tendsto (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr t)
      (Eventually.of_forall fun n => (h n).2)⟩
  shift t _ _ X h := ⟨(ambient A p).shift t X h.1,
    eq_scale a b t ((ambient A p).sub _ h.1) h.2⟩
  zero i _ := ⟨(ambient A p).zero i,(eq_ops f g).bot i⟩
  map t X h := ⟨(ambient A p).map t X h.1,(eq_ops f g).map t h.2⟩
  pull t X x Y y := ⟨(ambient A p).pull t X x.1 Y y.1,
    (eq_ops f g).inf x.2 ((eq_ops f g).comap t y.2)⟩
  diag X x Y y := ⟨(ambient A p).diag X x.1 Y y.1,diag x.2 y.2⟩
  scale t _ _ X h := ⟨(ambient A p).scale t X h.1,eq_scale a b t h.1 h.2⟩
  thicken := by
    intro t i _ X h
    refine ⟨(ambient A p).thicken t X h.1,?_⟩
    change f.app i _ = g.app i _
    rw [tube a,tube b,show f.app i X = g.app i X from h.2]
  limit := by
    intro i _ S h coh
    obtain ⟨X,m,t⟩ := (ambient A p).limit S (fun n => (h n).1) coh
    refine ⟨X,⟨m,unique_limit (a.maps X m) (b.maps X m) fun n => ?_⟩,t⟩
    rw [← tube a,← tube b,t]
    exact (h n).2
  points S := ⟨(ambient A p).points S,same _ S⟩
  action := by
    intro u i _ X h
    refine ⟨(ambient A p).action u X h.1,?_⟩
    change f.app i _ = g.app i _
    rw [a.moves u X h.1,b.moves u X h.1,show f.app i X = g.app i X from h.2]

theorem determined (m : Domain.NoSmaller A p) (a : Respects A B p f) (b : Respects A B p g)
    (same : Agreement f g) : f = g := by
  have cl (i : Type) [Fintype i] : ↑((place A p).C i) ⊆ equal f g i := by
    intro X h
    have k : X ∈ (equalizer a b same).cl i := by rw [(m.1 _ i).2]; exact h
    exact k.2
  let D : Domain.Family (place A p) := ⟨equal f g,eq_ops f g,cl,eq_closed a b⟩
  refine Hom.ext fun i _ X => ?_
  have h : X ∈ D.parts i := by rw [m.2 D i]; trivial
  exact h

theorem identity (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    Respects A A p (Hom.idImpl (place A p).toSubmoduleSystem) where
  continuous _ _ := continuous_id
  unit := rfl
  maps _ h := h
  scale _ _ _ _ _ := rfl
  moves _ _ _ _ _ := rfl

theorem no_hidden (m : Minimal A) (p : Nat.Primes) (u : MapAt A A p)
    (h : Respects A A p u)
    (sp : ∀ i [Fintype i] (S : A.M.Sub i), u.app i (A.realize p S) = A.realize p S) :
    u = Hom.idImpl (place A p).toSubmoduleSystem :=
  determined (m.2.2 p).1 h (identity A p) sp

end MinimalSystems
