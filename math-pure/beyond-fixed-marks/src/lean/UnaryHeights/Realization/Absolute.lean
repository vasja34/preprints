module

public import UnaryHeights.Realization.Cardinality

@[expose] public section

noncomputable section
namespace IntegralRealization
open RankConstruction RankConstruction.Hull ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open StreamModel

-- The vector presentation has exactly the same marked lattice.
abbrev absolute := omegaPrime

variable (r : GaussianModel.System) (p : Nat.Primes)

def Compatible (f : Arrow absolute (GaussianModel.model r) p) : Prop :=
  Marked r p (f.comp (forward p))

theorem initial_realized (hr : FixedRanks (GaussianModel.model r)) :
    ∃! f : Arrow absolute (GaussianModel.model r) p, Compatible r p f := by
  obtain ⟨g,hg,-⟩ := initial r p hr
  let f : Arrow absolute (GaussianModel.model r) p := g.comp (back p)
  have e : f.comp (forward p) = g := by
    refine Hom.ext fun i _ U => ?_
    exact congrArg (g.app i) (StreamModel.round p U)
  refine ⟨f, show Marked r p (f.comp (forward p)) from e.symm ▸ hg, ?_⟩
  intro h hh
  have u : h.comp (forward p) = f.comp (forward p) := (determined r p hh hg).trans e.symm
  refine Hom.ext fun i _ X => ?_
  obtain ⟨U,rfl⟩ := (transport p i).surjective X
  exact congrArg (fun a : Arrow GaussianModel.omega (GaussianModel.model r) p => a.app i U) u

theorem universal_realized (hr : FixedRanks (GaussianModel.model r)) :
    ∃! f : ∀ l, Arrow absolute (GaussianModel.model r) l, ∀ l, Compatible r l (f l) := by
  choose f hf using fun l => (initial_realized r l hr).exists
  exact ⟨f,hf,fun g hg => funext fun l => (initial_realized r l hr).unique (hg l) (hf l)⟩

theorem absolute_verified :
    Arithmetic (forget absolute) ∧ FixedRanks absolute ∧
    (∀ l, Generated absolute l ∧ VectorFrobenius absolute l ∧ ¬ HasSymmetry absolute l) ∧
    (∀ l, ∃! f, LiftLaw absolute l f) ∧
    (∀ s : GaussianModel.System, FixedRanks (GaussianModel.model s) →
      ∃! f : ∀ l, Arrow absolute (GaussianModel.model s) l, ∀ l, Compatible s l (f l)) :=
  ⟨check_laws absolute,result.1,result.2,lift_unique absolute,universal_realized⟩

theorem alternative :
    Arithmetic (forget Carriers.larger) ∧ FixedRanks Carriers.larger ∧
    (∀ l, Generated Carriers.larger l ∧ VectorFrobenius Carriers.larger l ∧
      Covers absolute Carriers.larger l ∧ Covers Carriers.larger absolute l ∧
      ∀ f : (absolute.res l).M.W → (Carriers.larger.res l).M.W, ¬ Function.Surjective f) :=
  ⟨check_laws _,Carriers.omega_valid,fun l => ⟨Carriers.dense_large l, Carriers.vector l,
    Carriers.reaches l,Carriers.returns l,Carriers.different l⟩⟩

end IntegralRealization
