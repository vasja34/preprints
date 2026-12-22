module

public import UnaryHeights.Minimality.Window

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem MarkedSystem MarkedSystem.LocalCore
open RankComparison
set_option maxHeartbeats 2200000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes}

abbrev Triple (A B : ArithmeticGaussianGeometry) := RankComparison.Family A B × (∀ p, MapAt A B p)
def Matches (A B : ArithmeticGaussianGeometry) (u : Triple A B) :=
  Compatible A B u.1 ∧ ∀ p, Respects A B p (u.2 p) ∧
    ∀ i [Fintype i] (S : A.M.Sub i),
      (u.2 p).app i (A.realize p S) = B.realize p (u.1.1.app i S)

def Embeds (A B : ArithmeticGaussianGeometry) (u : Triple A B) :=
  Matches A B u ∧ ∀ p, Measured A B p (u.1.2 p) ∧
    (∀ i [Fintype i] X Y, (place B p).rel ((u.2 p).app i X) ((u.2 p).app i Y) =
      (place A p).rel X Y) ∧
    ∀ i [Fintype i], ∀ X ∈ (place A p).L i, (u.2 p).app i X ∈ (place B p).L i

theorem rigid (m : Minimal A) {u v : Triple A B} (h : Matches A B u) (k : Matches A B v) :
    u = v := by
  have q := RankComparison.unique m.1.2.1.2 h.1 k.1
  refine Prod.ext q (funext fun l => determined (m.2.2 l).1 (h.2 l).1 (k.2 l).1 ?_)
  intro i _ S
  rw [(h.2 l).2,(k.2 l).2,q]

theorem unique_embedding (m : Minimal A) {u : Triple A B} (h : Embeds A B u) :
    ∃! v, Embeds A B v := ⟨u,h,fun _ t => rigid m t.1 h.1⟩

def inclusion (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : MapAt (Domain.reduce A) A p :=
  Domain.inc (small A p)

theorem include_laws (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    Respects (Domain.reduce A) A p (inclusion A p) where
  continuous := from_rel (fun _ _ _ _ => rfl)
  unit := rfl
  maps _ h := (LocalCore.least A p).inside _ h
  scale t _ _ X h := Domain.scale_up (small A p) t X h
  moves g _ _ _ h := Domain.moves (LocalCore.motion A p) g h

def into (A : ArithmeticGaussianGeometry) : Triple (Domain.reduce A) A :=
  ((Hom.idImpl _,fun _ => Hom.idImpl _),inclusion A)

theorem canonical (A : ArithmeticGaussianGeometry) : Embeds (Domain.reduce A) A (into A) := by
  refine ⟨⟨⟨⟨fun _ => rfl,fun i _ => ⟨OrderIso.refl _,fun _ => rfl⟩⟩,
      fun _ => ⟨fun _ _ => ⟨OrderIso.refl _,fun _ => rfl⟩,fun _ _ _ => rfl⟩⟩,
    fun l => ⟨include_laws A l,fun _ _ _ => rfl⟩⟩,
    fun l => ⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun i _ _ h => ?_⟩⟩
  exact (LocalCore.least A l).small i h

theorem reflection (h : Certified A) :
    Minimal (Domain.reduce A) ∧ ∃! u, Embeds (Domain.reduce A) A u :=
  ⟨invariant h,unique_embedding (invariant h) (canonical A)⟩

theorem same_places : ∃! u, Embeds Ω Ψ u ∧
    ∀ p i [Fintype i] X, (u.2 p).app i X = X := by
  obtain ⟨z,h,_⟩ := alternatives.2.2.1
  have geo : Geometric Ω Ψ (Hom.idImpl _) :=
    ⟨fun _ => rfl,fun _ _ => ⟨OrderIso.refl _,fun _ => rfl⟩⟩
  have e := RankComparison.determined h.1.1 geo
  let u : Triple Ω Ψ := (z,fun _ => Hom.idImpl _)
  have emb : Embeds Ω Ψ u := by
    refine ⟨⟨h.1,fun l => ⟨⟨from_rel (fun _ _ _ _ => rfl),rfl,fun _ h => h,fun _ {_} _ _ _ => rfl,fun _ {_} _ _ _ => rfl⟩,?_⟩⟩,
      fun l => ⟨h.2 l,fun _ _ _ _ => rfl,fun _ _ _ a => a⟩⟩
    intro i _ S
    change Ω.realize l S = Ψ.realize l (z.1.app i S)
    rw [e]
    rfl
  exact ⟨u,⟨emb,fun _ _ _ _ => rfl⟩,fun v t => rigid realized t.1.1 emb.1⟩

end MinimalSystems
