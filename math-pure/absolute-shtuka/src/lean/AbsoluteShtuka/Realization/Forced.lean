module

public import AbsoluteShtuka.Realization.Rigidity
public import AbsoluteShtuka.Realization.GaloisRank

@[expose] public section


/- Recover the full comparison profile from the local index data. -/
noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull AbsoluteShtuka.Construction
variable {r : System} {p : Nat.Primes}

theorem forced (h : FixedRanks (model r)) (p : Nat.Primes) : Profile r p := by
  intro ι κ _ _ t S
  obtain ⟨d,hd,u,law⟩ := integral_presentation p t
  apply mul_left_cancel₀ (show (d:ℝ) ≠ 0 by exact_mod_cast hd.ne')
  exact (law (model r) h S).trans (law omega frobenius S).symm

theorem rigidity (h : FixedRanks (model r)) (p : Nat.Primes) :
    Generated (model r) p ↔ ∃! f, Strict r p f :=
  ⟨fun gen => (classify r p).mp ⟨gen,forced h p⟩,
    fun e => ((classify r p).mpr e).1⟩

def trimmed (r : System) : System :=
  fun p => Arithmetic.AllDegreesForm.residueData (minimal (model r)) p

theorem trimmed_fixed (h : FixedRanks (model r)) : FixedRanks (model (trimmed r)) :=
  minimal_frob (model r) h

theorem trimmed_gen (r : System) (p : Nat.Primes) : Generated (model (trimmed r)) p := by
  let A := model r
  let B := model (trimmed r)
  let f : Arrow (minimal A) B p := Hom.idImpl _
  refine transports (f:=f) ?_ (fun _ _ x => ⟨x,rfl⟩) (dense A p)
  refine ⟨fun _ _ _ => rfl,fun _ _ s => ⟨s,rfl⟩,?_,fun g => ⟨g, fun _ _ _ => rfl⟩⟩
  intro x a
  refine ⟨x,a,?_⟩
  apply (iso_dim A p).injective_algebra_map
  exact (step_eq A p x a).trans (lift_red A p ((A.F x).step a)).symm

structure Embeds (r : System) (p : Nat.Primes) (f : Arrow omega (model r) p) : Prop where
  dim : SubAppCondition (M:=(omega.res p).M) (N:=((model r).res p).M) f
  red : ∀ ι [Fintype ι] (S : omega.M.Sub ι), f.app ι (omega.red p S) = (model r).red p S
  move : ∀ g ι [Fintype ι] (U : Spaces p ι),
    f.app ι (((omega.res p).act.hom g).app ι U) = (((model r).res p).act.hom g).app ι (f.app ι U)

theorem Embeds.cut {f : Arrow omega (model r) p} (hf : Embeds r p f) (x a) :
    f.app Unit (((omega.res p).F x).step a) = (((model r).res p).F x).step a := by
  rw [← all_steps,hf.red]
  rfl

theorem initial (h : FixedRanks (model r)) (p : Nat.Primes) :
    ∃! f, Embeds r p f := by
  obtain ⟨g,hg,_⟩ := (rigidity (trimmed_fixed h) p).mp (trimmed_gen r p)
  let f : Arrow omega (model r) p := (inc (model r) p).comp g
  have hf : Embeds r p f := by
    refine ⟨fun ι _ U => ((iso_dim (model r) p) ι _).trans (hg.dim ι U), ?_, ?_⟩
    · intro ι _ S
      exact (congrArg ((inc (model r) p).app ι) (hg.red ι S)).trans (lift_red (model r) p S)
    · intro a ι _ U
      exact (congrArg ((inc (model r) p).app ι) (hg.move a ι U)).trans (shift_eq (model r) p a _)
  refine ⟨f,hf,fun k hk => unique_map (generated p) k f hk.dim hf.dim
    (fun i _ S => (hk.red i S).trans (hf.red i S).symm)
    (fun x a => (hk.cut x a).trans (hf.cut x a).symm) ?_⟩
  intro u i _ U e
  rw [hk.move,hf.move,e]

theorem onto_iff {f : Arrow omega (model r) p} (e : Embeds r p f) :
    (∀ ι [Fintype ι], Function.Surjective (f.app ι)) ↔ Generated (model r) p := by
  refine ⟨fun s => transports (f:=f) ⟨e.dim,fun _ _ S => ⟨S,e.red _ S⟩,
    fun x a => ⟨x,a,e.cut x a⟩, fun g => ⟨g,e.move g⟩⟩ s (generated p), ?_⟩
  intro gen
  have table : Profile r p := by
    intro ι κ _ _ t S
    rw [← e.red ι S, ← Hom.app_map, e.dim]
  obtain ⟨k,hk,-⟩ := (classify r p).mp ⟨gen,table⟩
  have eq : f = k := by
    refine unique_map (generated p) _ _ e.dim hk.dim
      (fun i _ S => (e.red i S).trans (hk.red i S).symm)
      (fun x a => (e.cut x a).trans (hk.step x a).symm) ?_
    intro u i _ U h
    rw [e.move,hk.move,h]
  exact eq.symm ▸ hk.onto

#print axioms forced
#print axioms rigidity
#print axioms trimmed_gen
#print axioms initial
#print axioms onto_iff
end AbsoluteShtuka.Realization
