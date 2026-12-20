module

public import AbsoluteShtuka.Realization.Forced
public import AbsoluteShtuka.Realization.Determination

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull
open AbsoluteShtuka.Construction (System)
variable {r : System} {p : Nat.Primes}

structure Comparison (r : System) (p : Nat.Primes) (f : Arrow omegaPrime (AbsoluteShtuka.Construction.model r) p) : Prop where
  dim : SubAppCondition (M:=(omegaPrime.res p).M) (N:=((AbsoluteShtuka.Construction.model r).res p).M) f
  red : ∀ ι [Fintype ι] (S : omegaPrime.M.Sub ι),
    f.app ι (omegaPrime.red p S) = (AbsoluteShtuka.Construction.model r).red p S
  move : ∀ g ι [Fintype ι] (U : Bundle p ι),
    f.app ι (((omegaPrime.res p).act.hom g).app ι U) =
      (((AbsoluteShtuka.Construction.model r).res p).act.hom g).app ι (f.app ι U)

variable {f : Arrow omegaPrime (AbsoluteShtuka.Construction.model r) p}
theorem Comparison.cut (e : Comparison r p f) (x a) :
    f.app Unit (((omegaPrime.res p).F x).step a) = (((AbsoluteShtuka.Construction.model r).res p).F x).step a := by
  rw [all_cuts,e.red]
  rfl

theorem Comparison.pull (e : Comparison r p f) :
    Embeds r p (f.comp (forward p)) := by
  refine ⟨fun i _ U => (e.dim i _).trans (aligned p i U),e.red,?_⟩
  intro g i _ U
  exact (congrArg (f.app i) (on_move p g U).symm).trans (e.move g i _)

theorem Comparison.bijective_iff (e : Comparison r p f) :
    (∀ ι [Fintype ι], Function.Bijective (f.app ι)) ↔ Generated (AbsoluteShtuka.Construction.model r) p := by
  rw [← onto_iff e.pull]
  constructor
  · intro h i _ x
    obtain ⟨u,rfl⟩ := (h i).2 x
    obtain ⟨v,rfl⟩ := cover p i u
    exact ⟨v,rfl⟩
  · intro s i _
    exact ⟨fun _ _ eq => e.dim.injective_algebra_map eq,fun y =>
      let ⟨u,hu⟩ := s i y
      ⟨(forward p).app i u,hu⟩⟩

theorem universal (h : FixedRanks (AbsoluteShtuka.Construction.model r)) (p : Nat.Primes) :
    ∃! f, Comparison r p f := by
  obtain ⟨k,hk,-⟩ := initial h p
  let j : Arrow omegaPrime canon p := back p
  let f : Arrow omegaPrime (AbsoluteShtuka.Construction.model r) p := k.comp j
  have eh : Comparison r p f := by
    constructor
    · intro i _ V
      obtain ⟨U,rfl⟩ := cover p i V
      change rank (M:=((AbsoluteShtuka.Construction.model r).res p).M)
        (k.app i ((back p).app i ((send p).app i U))) = _
      rw [round,hk.dim]
      exact (aligned p i U).symm
    · intro i _ S
      exact (congrArg (k.app i) (round p (canon.red p S))).trans (hk.red i S)
    · intro g i _ V
      obtain ⟨U,rfl⟩ := cover p i V
      change k.app i ((back p).app i ((move p g).app i ((send p).app i U))) =
        (((AbsoluteShtuka.Construction.model r).res p).act.hom g).app i (k.app i ((back p).app i ((send p).app i U)))
      rw [on_move,round,round]
      exact hk.move g i U
  refine ⟨f,eh,fun g hg => unique_map (generated p) g f hg.dim eh.dim
    (fun i _ S => (hg.red i S).trans (eh.red i S).symm)
    (fun x a => (hg.cut x a).trans (eh.cut x a).symm) ?_⟩
  intro a i _ U eq
  rw [hg.move,eh.move,eq]

theorem all_primes (r : System) (h : FixedRanks (AbsoluteShtuka.Construction.model r)) :
    ∃! f : ∀ p : Nat.Primes, Arrow omegaPrime (AbsoluteShtuka.Construction.model r) p,
      ∀ p, Comparison r p (f p) := by
  choose f hf using fun p => (universal h p).exists
  exact ⟨f,hf,fun g hg => funext fun p => (universal h p).unique (hg p) (hf p)⟩

theorem minimal_isomorphism (r : System) (h : FixedRanks (AbsoluteShtuka.Construction.model r)) :
    (∀ p, Generated (AbsoluteShtuka.Construction.model r) p) ↔
      ∃! f : ∀ p : Nat.Primes, Arrow omegaPrime (AbsoluteShtuka.Construction.model r) p,
        ∀ p, Comparison r p (f p) ∧ ∀ ι [Fintype ι], Function.Bijective ((f p).app ι) := by
  constructor
  · intro gen
    obtain ⟨f,e,u⟩ := all_primes r h
    exact ⟨f,fun p => ⟨e p,(e p).bijective_iff.mpr (gen p)⟩,fun g hg => u g fun p => (hg p).1⟩
  · rintro ⟨_,e,-⟩ p
    exact (e p).1.bijective_iff.mp (e p).2

#print axioms Comparison.cut
#print axioms Comparison.bijective_iff
#print axioms universal
#print axioms all_primes
#print axioms minimal_isomorphism
end AbsoluteShtuka.Realization
