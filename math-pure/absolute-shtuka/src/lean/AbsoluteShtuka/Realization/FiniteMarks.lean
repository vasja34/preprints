module

public import AbsoluteShtuka.Realization.Smallest

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.RealValuedLattice AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes}

theorem finite_ext (gen : SpecialMinimal A p) {f g : Arrow A B p}
    (hf : SubAppCondition (M:=(A.res p).M) (N:=(B.res p).M) f)
    (hg : SubAppCondition (M:=(A.res p).M) (N:=(B.res p).M) g)
    (e : ∀ i [Fintype i] (S : A.M.Sub i), A.toGaussianGeometry.IsStepGenerated S →
      f.app i (A.red p S) = g.app i (A.red p S)) : f = g := by
  let V (i) [Fintype i] := {X | f.app i X = g.app i X}
  have ops : SubBotInfAppData (M:=(A.res p).M.toSubmoduleSystem) V := by
    unfold V
    constructor <;> simp only [Set.mem_ofPred_eq]
    · intro j _
      rw [Hom.app_eq_bot,Hom.app_eq_bot]
    · intro j _ X Y a b
      rw [Hom.app_identity,Hom.app_identity,a,b]
    · intro j _ X Y a b
      rw [Hom.app_sup,Hom.app_sup,a,b]
    · intro i j _ _ t X a
      rw [Hom.app_map,Hom.app_map,a]
    · intro i j _ _ t X a
      rw [Hom.app_comap,Hom.app_comap,a]
  have close : ∀ i [Fintype i], rankClosure (L:=(A.res p).M.Sub i) (V i) ⊆ V i := by
    intro j _ X hx
    apply eq_of_rel_add_rel_eq_zero (L:=(B.res p).M.Sub j)
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (rank_distance_nonneg ..)
    obtain ⟨Y,hy,d⟩ := hx _ (half_pos he)
    have t := rel_triangle (L:=(B.res p).M.Sub j) (f.app j X) (f.app j Y) (g.app j X)
    change f.app j Y = g.app j Y at hy
    rw [hf.rank_distance_app,hy,hg.rank_distance_app,sup_comm_inf_comm_eq Y] at t
    linarith
  exact Hom.ext fun i _ X => (show X ∈ V i from (gen V ops close e i).symm ▸ Set.mem_univ X)

abbrev Extensions := ∀ p : Nat.Primes, ResidueData Ω.toGaussianGeometry (Ω.specializationData p) (AlgebraicClosureZMod p)
def expand (r : Extensions) : AbsoluteShtuka.Construction.System := fun p =>
  { res := (r p).res
    red := (r p).red
    rank_reduction := (r p).rank_reduction
    reduce_step := (r p).reduce_step
    reduce_action := (r p).reduce_action
    reduce_direct_sum := (r p).reduce_direct_sum
    polynomial_identity_bound := (r p).polynomial_identity_bound }

abbrev target (r : Extensions) := AbsoluteShtuka.Construction.model (expand r)
abbrev arrows (r : Extensions) := ∀ p, Arrow Ω (target r) p
def Marked (r : Extensions) (f : arrows r) : Prop :=
  ∀ p, SubAppCondition (M:=(Ω.res p).M) (N:=((r p).res.M)) (f p) ∧
    ∀ i [Fintype i] (S : Ω.M.Sub i), Ω.toGaussianGeometry.IsStepGenerated S →
      (f p).app i (Ω.red p S) = (r p).red S

theorem unique_finite (r : Extensions) (h : FixedRanks (target r)) :
    ∃! f : arrows r, Marked r f := by
  obtain ⟨f,hf,-⟩ := all_primes (expand r) h
  refine ⟨f,fun p => ⟨(hf p).dim,fun i _ S _ => (hf p).red i S⟩,fun g hg => funext fun p => ?_⟩
  exact finite_ext (B:=target r) (smallest.2 p).2 (f:=g p) (g:=f p) (hg p).1 (hf p).dim
    (fun i _ S m => ((hg p).2 i S m).trans ((hf p).red i S).symm)

theorem automatic (r : Extensions) (h : FixedRanks (target r)) (f : arrows r) (m : Marked r f) :
    ∀ p, Comparison (expand r) p (f p) ∧
      ((∀ i [Fintype i], Function.Bijective ((f p).app i)) ↔ Generated (target r) p) := by
  obtain ⟨g,hg,-⟩ := all_primes (expand r) h
  have n : Marked r g := fun p => ⟨(hg p).dim,fun i _ S _ => (hg p).red i S⟩
  rw [(unique_finite r h).unique m n]
  exact fun p => ⟨hg p,(hg p).bijective_iff⟩

#print axioms finite_ext
#print axioms expand
#print axioms unique_finite
#print axioms automatic
end AbsoluteShtuka.Realization
