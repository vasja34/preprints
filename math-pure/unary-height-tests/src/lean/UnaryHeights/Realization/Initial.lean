module

public import UnaryHeights.Realization.Forced

@[expose] public section

noncomputable section
namespace IntegralRealization
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem Arithmetic.AllDegreesForm
open RankConstruction RankConstruction.Hull GaussianModel

variable (r : System) (p : Nat.Primes)

-- No density, surjectivity, profile equality or operator is imposed on a map.
structure Marked (f : Arrow omega (model r) p) : Prop where
  dim : SubAppCondition (M := (omega.res p).M) (N := ((model r).res p).M) f
  red : ∀ ι [Fintype ι] (S : omega.M.Sub ι), f.app ι (omega.red p S) = (model r).red p S
  move : ∀ g ι [Fintype ι] (U : Spaces p ι),
    f.app ι (((omega.res p).act.hom g).app ι U) = (((model r).res p).act.hom g).app ι (f.app ι U)

theorem cuts {f : Arrow omega (model r) p} (hf : Marked r p f) (x : PartitionPath MixedAlphabetIndex) (a : ℝ) :
    f.app Unit (((omega.res p).F x).step a) = (((model r).res p).F x).step a := by
  rw [← all_steps]
  exact hf.red Unit _

theorem determined {f g : Arrow omega (model r) p} (hf : Marked r p f) (hg : Marked r p g) : f = g :=
  unique_map (generated p) f g hf.dim hg.dim
    (fun i _ s => (hf.red i s).trans (hg.red i s).symm)
    (fun x a => (cuts r p hf x a).trans (cuts r p hg x a).symm)
    (fun u i _ s e => by rw [hf.move,hg.move,e])

def trim : System := fun l => residueData (minimal (model r)) l

theorem trimmed (hf : FixedRanks (model r)) : ∃! f, Strict (trim r) p f :=
  by
    let f : Arrow (minimal (model r)) (model (trim r)) p :=
      ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
    have h : Preserves (minimal (model r)) (model (trim r)) p f := by
      refine ⟨fun _ _ _ => rfl, fun _ _ S => ⟨S,rfl⟩, ?_, fun g => ⟨g,fun _ _ _ => rfl⟩⟩
      intro x a
      refine ⟨x,a,(iso_dim (model r) p).injective_algebra_map ?_⟩
      exact (step_eq (model r) p x a).trans (lift_red (model r) p ((omega.F x).step a)).symm
    exact (minimal_unique p (trim r) (minimal_frob (model r) hf)).mp
      (transports h (fun _ _ s => ⟨s,rfl⟩) (dense (model r) p))

theorem inclusion {g} (hg : Strict (trim r) p g) :
    Marked r p ((inc (model r) p).comp g) := by
  refine ⟨hg.dim.comp (iso_dim (model r) p),?_,?_⟩
  · intro j _ S
    exact (congrArg ((inc (model r) p).app j) (hg.red j S)).trans (lift_red (model r) p S)
  · intro a j _ U
    exact (congrArg ((inc (model r) p).app j) (hg.move a j U)).trans
      (shift_eq (model r) p a (g.app j U))

theorem initial (hf : FixedRanks (model r)) :
    ∃! f : Arrow omega (model r) p, Marked r p f := by
  obtain ⟨g,hg,-⟩ := trimmed r p hf
  have h := inclusion r p hg
  exact ⟨_,h,fun _ k => determined r p k h⟩

theorem exact_range (hf : FixedRanks (model r)) {f} (h : Marked r p f)
    (ι : Type) [Fintype ι] : Set.range (f.app ι) = hull (model r) p ι := by
  obtain ⟨g,hg,-⟩ := trimmed r p hf
  rw [determined r p h (inclusion r p hg)]
  exact (Function.Surjective.range_comp (hg.onto ι) (g := ((inc (model r) p).app ι))).trans
    (laws (model r) p).range_inclusion_app

theorem universal :
    FixedRanks (model r) ↔ ∃! f : ∀ l, Arrow omega (model r) l, ∀ l, Marked r l (f l) := by
  constructor
  · intro h
    choose f hf using fun l => (initial r l h).exists
    exact ⟨f,hf,fun g hg => funext fun l => determined r l (hg l) (hf l)⟩
  · rintro ⟨f,hf,-⟩ l ι κ _ _ t S
    have h := hf l
    have eq (u : Matrix κ ι (AlgebraicClosureZMod l)) : test (model r) l u S = test omega l u S := by
      unfold test
      erw [← h.red ι S,← Hom.app_map,h.dim]
    exact (eq _).trans ((frobenius l t S).trans (eq t).symm)

end IntegralRealization
