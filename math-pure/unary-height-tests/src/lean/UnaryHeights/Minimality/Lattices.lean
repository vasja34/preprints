module

public import UnaryHeights.Minimality.Criterion

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem MarkedSystem MarkedSystem.LocalCore
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {f : MapAt A B p}
set_option maxHeartbeats 1500000

def good (f : MapAt A B p) (i : Type) [Fintype i] : Sublattice ((place A p).Sub i) where
  carrier := {X | X ∈ (place A p).L i ∧ f.app i X ∈ (place B p).L i}
  supClosed' := fun _ h _ k => ⟨((place A p).L i).sup_mem h.1 k.1, by
    rw [map_sup]; exact ((place B p).L i).sup_mem h.2 k.2⟩
  infClosed' := fun _ h _ k => ⟨((place A p).L i).inf_mem h.1 k.1, by
    rw [map_inf]; exact ((place B p).L i).inf_mem h.2 k.2⟩

def preimage (a : Test A B p f) : Allowed A p where
  lat := good f
  cl := (place A p).C
  small _ _ _ h := h.1
  inside _ _ := le_rfl
  sub i _ _ h := (place A p).L_le_C i h.1
  basic i _ := ⟨(ambient A p).basic i,by rw [base a.laws]; exact (place B p).pow_mem i⟩
  inv t X h Y k := ⟨(ambient A p).inv t X h.1 Y k.1,by
    rw [map_inf,Hom.app_comap]; exact (place B p).inf_comap_mem t _ h.2 _ k.2⟩
  add t X h Y k := ⟨(ambient A p).add t X h.1 Y k.1,by
    rw [map_sup,Hom.app_map]; exact (place B p).map_sup_mem t _ h.2 _ k.2⟩
  split := by
    intro i j _ _ _ t s e
    constructor
    · intro X h
      refine ⟨((ambient A p).split t s e).1 _ h.1,?_⟩
      rw [Hom.app_map]
      exact ((place B p).map_mem' t s e).1 _ h.2
    · intro X h
      refine ⟨((ambient A p).split t s e).2 _ h.1,?_⟩
      rw [Hom.app_comap]
      exact ((place B p).map_mem' t s e).2 _ h.2
  sum X h Y k := ⟨(ambient A p).sum X h.1 Y k.1,by
    rw [Hom.app_direct_sum]; exact (place B p).directSum_mem _ h.2 _ k.2⟩
  closed := by
    intro i _ X Y h t
    refine ⟨(place A p).closed X Y (fun n => (h n).1) t,
      (place B p).closed (fun n => f.app i (X n)) _ (fun n => (h n).2) ?_⟩
    simp only [a.index]
    exact t
  shift t _ _ X h := ⟨(ambient A p).shift t X h.1,by
    rw [a.laws.scale t X ((ambient A p).sub _ h.1)]; exact (ambient B p).shift t _ h.2⟩
  zero := (place A p).bot_mem'
  map := (place A p).map_mem_C
  pull := (place A p).inf_comap_mem_C
  diag := (place A p).directSum_mem_C
  scale := (place A p).scale_mem_C
  thicken t _ _ X h := ⟨(place A p).sup_scale_mem_L t X h,by
    rw [tube a.laws]; exact (place B p).sup_scale_mem_L t _ (a.laws.maps X h)⟩
  limit X h := (place A p).limit X (fun n => (h n).1)
  points S := (A.isPure_and_localRank_eq_rank p S).1.1
  action := (A.localAct p).mem

theorem lattice (m : Domain.NoSmaller A p) (a : Test A B p f)
    (i : Type) [Fintype i] (X : (place A p).Sub i) (h : X ∈ (place A p).L i) :
    f.app i X ∈ (place B p).L i := by
  have k : X ∈ (preimage a).lat i := by rw [(m.1 _ i).1]; exact h
  exact k.2

end MinimalSystems
