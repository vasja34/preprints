module

public import UnaryHeights.Comparison.Detector

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem
open IntegralRealization.Balance
open RankConstruction (Query FixedRanks)
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric

abbrev Special (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) := RankConstruction.Hull.Arrow A B p
def Core (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∀ i [Fintype i], DenseRange (Query.value (A := A) (p := p) (κ := i))
def Link (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (f : Arrow A B) (m : Special A B p) : Prop :=
  (∀ i [Fintype i], ∃ φ : Layer A p i ≃o Layer B p i, ∀ x, φ x = m.app i x) ∧
    ∀ i [Fintype i] (S : A.M.Sub i), m.app i (A.red p S) = B.red p (f.app i S)
abbrev Measured (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (m : Special A B p) :=
  SubAppCondition (M := (A.res p).M) (N := (B.res p).M) m

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i j : Type} [Fintype i] [Fintype j]
  {f : Arrow A B} {m n : Special A B p}

theorem generated_core (g : RankConstruction.Hull.Generated A p) (a : NormAt A p) : Core A p :=
  dense_source A p g a

theorem on_query (a : Link A B p f m) (q : Query A p i) :
    m.app i q.value = (send A p B f q).value := by
  simp only [Query.value,send,Hom.app_map,Hom.app_identity,Hom.app_comap,Hom.app_eq_bot,a.2]
  rfl

-- No dimension, continuity, G-equivariance or Frobenius hypothesis on either arrow.
theorem link_unique (c : Core A p) (a : Link A B p f m) (b : Link A B p f n) : m = n := by
  refine Hom.ext fun k _ x => ?_
  obtain ⟨r,hr⟩ := a.1 k
  obtain ⟨s,hs⟩ := b.1 k
  have e : r = s := order_ext (c k) fun t => by rw [hr,hs,on_query a,on_query b]
  rw [← hr,← hs,e]

theorem necessary (g : Geometric A B f) (a : Link A B p f m) (d : Measured A B p m) :
    Transfers A B p := by
  apply transfer_iff.mpr
  intro q
  unfold read
  rw [← IntegralRealization.forced,← IntegralRealization.forced]
  unfold IntegralRealization.ztest IntegralRealization.test
  rw [← d Unit,Hom.app_map,a.2,on_terms g.1]

section Construct
variable (ca : Core A p) (cb : Core B p) (g : Geometric A B f) (h : Coincide A p B f)
include ca cb g h

theorem special_exists (i : Type) [Fintype i] :
    ∃! m, Matches A p B f i m := by
  refine GaussianModel.reconstruct _ _ (ca i) ?_ (distance A p B f h)
  intro U
  refine closure_mono ?_ (cb i U)
  rintro _ ⟨q,rfl⟩
  obtain ⟨r,hr⟩ := g.2 q.vars
  obtain ⟨X,hX⟩ := r.surjective q.space
  rw [hr] at hX
  refine ⟨{vars := q.vars,eqs := q.eqs,space := X,out := q.out,eqn := q.eqn},?_⟩
  simp only [send,hX]

def spec (ca : Core A p) (cb : Core B p) (g : Geometric A B f) (h : Coincide A p B f)
    (i : Type) [Fintype i] := (special_exists ca cb g h i).exists.choose
theorem spec_law (i : Type) [Fintype i] : Matches A p B f i (spec ca cb g h i) :=
  (special_exists ca cb g h i).exists.choose_spec

theorem spec_red (S : A.M.Sub i) :
    spec ca cb g h i (A.red p S) = B.red p (f.app i S) := by
  classical
  let q : Query A p i := {vars := i,eqs := i,space := S,out := 1,eqn := 0}
  have t := (spec_law ca cb g h i).2.2 q
  change spec ca cb g h i (((A.red p S) ⊓ Sub.comap (0 : Matrix i i (AlgebraicClosureZMod p)) ⊥).map
    (1 : Matrix i i (AlgebraicClosureZMod p))) =
    (((B.red p (f.app i S)) ⊓ Sub.comap (0 : Matrix i i (AlgebraicClosureZMod p)) ⊥).map
      (1 : Matrix i i (AlgebraicClosureZMod p))) at t
  simpa only [Sub.comap_submodule_eq_top,inf_top_eq,Sub.matrix_eq_s] using t

theorem spec_zero : spec ca cb g h i ⊥ = ⊥ := by
  rw [← A.red_eq_bot p,spec_red,Hom.app_eq_bot,B.red_eq_bot]

theorem spec_order (U V : Layer A p i) :
    spec ca cb g h i U ≤ spec ca cb g h i V ↔ U ≤ V :=
  GaussianModel.preserve_order (spec_law ca cb g h i).1 (spec_zero ca cb g h) U V

theorem spec_map (t : Matrix j i (AlgebraicClosureZMod p)) (U : Layer A p i) :
    spec ca cb g h j (U.map t) = (spec ca cb g h i U).map t := by
  have cont (M : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod p)) : Continuous (fun V : M.Sub i => V.map t) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
      rw [NNReal.coe_one,one_mul]; exact rank_distance_image_le (M := M) t x y)).continuous
  refine (ca i).induction_on U (p := fun V =>
      spec ca cb g h j (V.map t) = (spec ca cb g h i V).map t)
    (isClosed_eq ((spec_law ca cb g h j).1.continuous.comp (cont _))
      ((cont _).comp (spec_law ca cb g h i).1.continuous)) ?_
  intro q
  let k : Query A p j :=
    {vars := q.vars, eqs := q.eqs, space := q.space, out := t * q.out, eqn := q.eqn}
  rw [(spec_law ca cb g h i).2.2,show q.value.map t = k.value from Sub.h_identity ..,
    (spec_law ca cb g h j).2.2]
  exact (Sub.h_identity _ _ _).symm

theorem spec_pre (t : Matrix j i (AlgebraicClosureZMod p)) (V : Layer A p j) :
    spec ca cb g h i (V.comap t) = (spec ca cb g h j V).comap t := by
  apply eq_of_forall_le_iff
  intro X
  obtain ⟨U,rfl⟩ := (spec_law ca cb g h i).2.1 X
  rw [spec_order,← Sub.comap_submodule_iff,← Sub.comap_submodule_iff,← spec_map,spec_order]

theorem lift : ∃ m : Special A B p, Link A B p f m ∧ Measured A B p m := by
  let e (k : Type) [Fintype k] : Layer A p k ≃o Layer B p k :=
    ⟨Equiv.ofBijective _ ⟨(spec_law ca cb g h k).1.injective,(spec_law ca cb g h k).2.1⟩,
      spec_order ca cb g h _ _⟩
  let l : Special A B p := {
    app := fun k _ => { toFun := e k, map_sup' := (e k).map_sup, map_inf' := (e k).map_inf
                        map_top' := (e k).map_top, map_bot' := (e k).map_bot }
    app_map := spec_map ca cb g h
    app_comap := spec_pre ca cb g h }
  exact ⟨l,⟨fun k _ => ⟨e k,fun _ => rfl⟩,fun _ _ => spec_red ca cb g h⟩,
    fun k _ => GaussianModel.preserve_dim (spec_law ca cb g h k).1 (spec_zero ca cb g h)⟩
end Construct

end RankComparison
