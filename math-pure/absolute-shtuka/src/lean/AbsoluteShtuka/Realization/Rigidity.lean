module

public import AbsoluteShtuka.Realization.Classification

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Construction
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RealValuedLattice AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull
attribute [local instance] RealValuedLattice.metricSpaceInProof
variable {r : System} {p : Nat.Primes}

structure Strict (r : System) (p : Nat.Primes) (f : Arrow omega (model r) p) : Prop where
  dim : SubAppCondition (M := (omega.res p).M) (N := ((model r).res p).M) f
  onto : ∀ ι [Fintype ι], Function.Surjective (f.app ι)
  red : ∀ ι [Fintype ι] (S : omega.M.Sub ι), f.app ι (omega.red p S) = (model r).red p S
  step : ∀ x a, f.app Unit (((omega.res p).F x).step a) = (((model r).res p).F x).step a
  move : ∀ g ι [Fintype ι] (U : Spaces p ι),
    f.app ι (((omega.res p).act.hom g).app ι U) = (((model r).res p).act.hom g).app ι (f.app ι U)

theorem cmp_move (gen : Generated (model r) p) (prof : Profile r p)
    (g : renamingGroup MixedAlphabetIndex) (ι : Type) [Fintype ι] (U : Spaces p ι) :
    cmp gen prof ι (((omega.res p).act.hom g).app ι U) =
      (((model r).res p).act.hom g).app ι (cmp gen prof ι U) := by
  have cont (C : ArithmeticGaussianGeometry) : Continuous (((C.res p).act.hom g).app ι) := by
    have hi : SubAppCondition (M := (C.res p).M) (N := (C.res p).M) ((C.res p).act.hom g) :=
      (C.res p).rank_act g
    exact (Isometry.of_dist_eq (f := ((C.res p).act.hom g).app ι) hi.rank_distance_app).continuous
  refine (query_dense p ι).induction_on U (p := fun V =>
      cmp gen prof ι (((omega.res p).act.hom g).app ι V) =
        (((model r).res p).act.hom g).app ι (cmp gen prof ι V))
    (isClosed_eq ((cmp_iso gen prof ι).continuous.comp (cont omega))
      ((cont (model r)).comp (cmp_iso gen prof ι).continuous)) ?_
  intro q
  have h {C : ArithmeticGaussianGeometry} (k : Query C p ι) :
      ((C.res p).act.hom g).app ι k.value = ({k with space := (C.act.hom g).app _ k.space} : Query C p ι).value := by
    simp only [Query.value, Hom.app_map, Hom.app_identity, Hom.app_comap, Hom.app_eq_bot, C.red_act]
  rw [h,eval_query,eval_query,h]
  rfl

theorem strict_arrow (gen : Generated (model r) p) (prof : Profile r p) :
    Strict r p (arrow gen prof) := by
  refine ⟨fun ι _ => preserve_dim (cmp_iso gen prof ι) (cmp_zero gen prof),
    fun ι _ => cmp_sur gen prof ι, fun _ _ => cmp_red gen prof, ?_, cmp_move gen prof⟩
  intro x a
  rw [← all_steps]
  exact cmp_red gen prof _

theorem classify (r : System) (p : Nat.Primes) :
    Generated (model r) p ∧ Profile r p ↔ ∃! f, Strict r p f := by
  constructor
  · rintro ⟨h,k⟩
    have x := strict_arrow h k
    refine ⟨_, x, fun f y => unique_map (generated p) f _ y.dim x.dim
      (fun i _ s => (y.red i s).trans (x.red i s).symm)
      (fun u a => (y.step u a).trans (x.step u a).symm) ?_⟩
    intro g i _ u e
    rw [y.move,x.move,e]
  · rintro ⟨f,h,-⟩
    have pres : Preserves omega (model r) p f :=
      ⟨h.dim, fun i _ s => ⟨s,h.red i s⟩, fun x a => ⟨x,a,h.step x a⟩, fun g => ⟨g,h.move g⟩⟩
    refine ⟨transports pres h.onto (generated p), ?_⟩
    intro ι κ _ _ t S
    rw [← h.red ι S, ← Hom.app_map, h.dim]

theorem strict_bijection {f} (h : Strict r p f) (ι : Type) [Fintype ι] :
    Function.Bijective (f.app ι) :=
  ⟨fun _ _ e => h.dim.injective_algebra_map e,h.onto ι⟩

open Cardinal in
theorem continuum : #Mask = 𝔠 := by
  have card : #Nat.Primes = ℵ₀ := mk_eq_aleph0 _
  rw [show Mask = (Nat.Primes → Bool) from rfl,mk_arrow,card,mk_bool,lift_aleph0,lift_ofNat,two_power_aleph0]

#print axioms cmp_move
#print axioms strict_arrow
#print axioms classify
#print axioms strict_bijection
#print axioms continuum
end AbsoluteShtuka.Construction
