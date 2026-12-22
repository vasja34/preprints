module

public import UnaryHeights.Comparison.Residue

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem
open IntegralRealization.Balance
open RankConstruction (Query)
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i j : Type} [Fintype i] [Fintype j]
  {f : Arrow A B} {m : Special A B p}

-- This law need not contain a metric condition. It includes Frobenius and
-- the Galois action, whenever those actions have been constructed.
structure Twist (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (σ : AlgebraicClosureZMod p → AlgebraicClosureZMod p) where
  run : ∀ k [Fintype k], Layer A p k ≃o Layer A p k
  red : ∀ k [Fintype k] (S : A.M.Sub k), run k (A.red p S) = A.red p S
  image : ∀ k l [Fintype k] [Fintype l] (t : Matrix l k (AlgebraicClosureZMod p)) (U : Layer A p k),
    run l (U.map t) = (run k U).map (t.map σ)

variable {σ : AlgebraicClosureZMod p → AlgebraicClosureZMod p}
theorem twist_pre (a : Twist A p σ) (t : Matrix j i (AlgebraicClosureZMod p)) (U : Layer A p j) :
    a.run i (U.comap t) = (a.run j U).comap (t.map σ) := by
  apply eq_of_forall_le_iff
  intro X
  obtain ⟨V,rfl⟩ := (a.run i).surjective X
  rw [OrderIso.le_iff_le,← comap_submodule_iff,← comap_submodule_iff,← a.image,OrderIso.le_iff_le]

theorem twist_query (a : Twist A p σ) (q : Query A p i) :
    a.run i q.value = (A.red p q.space ⊓ Sub.comap (q.eqn.map σ) ⊥).map (q.out.map σ) := by
  rw [Query.value,a.image,OrderIso.map_inf,a.red,twist_pre,OrderIso.map_bot]

theorem intertwines (c : Core A p) (h : Link A B p f m) (a : Twist A p σ) (b : Twist B p σ)
    (U : Layer A p i) : m.app i (a.run i U) = b.run i (m.app i U) := by
  obtain ⟨r,hr⟩ := h.1 i
  have k : (a.run i).trans r = r.trans (b.run i) := by
    apply order_ext (c i)
    intro q
    rw [OrderIso.trans_apply,OrderIso.trans_apply,hr,hr,on_query h,twist_query,twist_query]
    rw [Hom.app_map,Hom.app_identity,Hom.app_comap,Hom.app_eq_bot,h.2]
    rfl
  rw [← hr,← hr]
  exact DFunLike.congr_fun k U

theorem twist_unique (c : Core A p) (a b : Twist A p σ) (k : Type) [Fintype k] :
    a.run k = b.run k :=
  order_ext (c k) fun q => by rw [twist_query,twist_query]

theorem action (c : Core A p) (g : Geometric A B f) (h : Link A B p f m) (d : Measured A B p m)
    (u : renamingGroup MixedAlphabetIndex) (U : Layer A p i) :
    m.app i (((A.res p).act.hom u).app i U) = ((B.res p).act.hom u).app i (m.app i U) := by
  have iso : Isometry (m.app i) := Isometry.of_dist_eq (fun x y => d.rank_distance_app x y)
  have cont (C : ArithmeticGaussianGeometry) : Isometry (((C.res p).act.hom u).app i) := by
    have a : SubAppCondition (M := (C.res p).M) (N := (C.res p).M)
        ((C.res p).act.hom u) := (C.res p).rank_act u
    exact Isometry.of_dist_eq fun X Y => a.rank_distance_app X Y
  refine (c i).induction_on U (p := fun V =>
      m.app i (((A.res p).act.hom u).app i V) = ((B.res p).act.hom u).app i (m.app i V))
    (isClosed_eq (iso.continuous.comp (cont A).continuous)
      ((cont B).continuous.comp iso.continuous)) ?_
  intro q
  simp only [Query.value,Hom.app_map,Hom.app_identity,Hom.app_comap,Hom.app_eq_bot,h.2,
    ← A.red_act,← B.red_act,(automatic g).2]

end RankComparison
