module

public import UnaryHeights.Minimality.Carrier

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework MarkedSystem RankComparison Function
open RankConstruction (Query)
variable {A B : ArithmeticGaussianGeometry}
set_option maxHeartbeats 1600000

def LocalTests (A B : ArithmeticGaussianGeometry) := ∀ p, ∃ f, Test A B p f

theorem local_to_global (m : Minimal A) (t : Entire B) :
    LocalTests A B ↔ ∃! u, Embeds A B u := by
  constructor
  · intro h
    choose f cf using h
    obtain ⟨z,g,_⟩ := (global_iff m.1.2.1 t).mp (fun p => detects (cf p))
    apply unique_embedding m (u := (z,f))
    exact ⟨⟨g.1,fun p => ⟨(cf p).laws,recover (cf p) g.1.1⟩⟩,
      fun p => ⟨g.2 p,(cf p).index,lattice (m.2.2 p).1 (cf p)⟩⟩
  · rintro ⟨u,g,_⟩ p
    exact ⟨u.2 p,(g.1.2 p).1,(g.2 p).2.1,fun i _ e => ((marks g.1).2 p).2.2 i e |>.2⟩

theorem unique_tests (m : Minimal A) (p : Nat.Primes) {f g : MapAt A B p}
    (h : Test A B p f) (k : Test A B p g) : f = g :=
  from_finite (m.2.2 p).1 h.laws k.laws fun i _ e => (h.finite i e).trans (k.finite i e).symm

def TensorLaw (C : ArithmeticGaussianGeometry) (l : Nat.Primes) : Prop :=
  let _ : Fact l.val.Prime := ⟨l.2⟩
  ∀ (a : Frob C l) (i j : Type) [Fintype i] [Fintype j] (q : Query C l i) (r : Query C l j),
    let F := ⇑(a.run i)
    let G := ⇑(a.run j)
    let P := Products.P F q.value G r.value l.val (AlgebraicClosureZMod l)
    Bijective (Products.external F q.value G r.value l.val (AlgebraicClosureZMod l)) ∧
    Module.finrank (ZMod l.val) P = minimalPeriod F q.value * minimalPeriod G r.value

theorem tensor_all (C : ArithmeticGaussianGeometry) (l : Nat.Primes) : TensorLaw C l := by
  let _ : Fact l.val.Prime := ⟨l.2⟩
  intro a i j _ _ q r
  exact ⟨Products.tensor _ _ _ _ _ _ (periodic a q),
    Products.dimensions _ _ _ _ _ _ (periodic a q) (periodic a r)⟩

def Result (C : ArithmeticGaussianGeometry) :=
  Minimal C ∧ Spec.Dimension C.M.toSubmoduleSystem C.M.rel ∧
  (∀ p, Spec.LocalLaws (C.pl p).T ∧ Spec.Dimension (C.res p).M.toSubmoduleSystem (C.res p).M.rel ∧
    Artin C p ∧ TensorLaw C p ∧ Unchanged C p ∧
    (¬ FiniteDimensional ℚ C.M.W ∧ ¬ FiniteDimensional (AlgebraicClosureZMod p) (C.res p).M.W)) ∧
  (∀ B : ArithmeticGaussianGeometry, Entire B → (LocalTests C B ↔ ∃! u, Embeds C B u)) ∧
  ∀ B : ArithmeticGaussianGeometry, ∀ u v, OnMarks C B u → OnMarks C B v → u = v

theorem complete (m : Minimal A) : Result A :=
  ⟨m,Spec.indices _,fun p => ⟨Spec.all_scales _,Spec.indices _,from_axioms m.1 p,
    tensor_all A p,(fixed_iff A p).mp (m.2.2 p).1,infinite_carriers A p⟩,fun _ t => local_to_global m t,
    fun _ _ _ a b => finite_rigid m a b⟩

theorem absolute : Result Ω := complete realized

theorem existence : ∃ A : ArithmeticGaussianGeometry, Result A := ⟨Ω,absolute⟩

theorem different : Result Ω ∧ Result Ψ ∧ (∃! u, Embeds Ω Ψ u) ∧
    ∀ p, ∀ f : (Ω.res p).M.W → (Ψ.res p).M.W, ¬ Surjective f := by
  obtain ⟨_,⟨e,_⟩,_⟩ := same_places
  exact ⟨absolute,complete second,unique_embedding realized e,alternatives.2.2.2⟩

end MinimalSystems
