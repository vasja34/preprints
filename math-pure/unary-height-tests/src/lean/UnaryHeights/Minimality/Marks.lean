module

public import UnaryHeights.Minimality.Tubes

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem MarkedSystem MarkedSystem.LocalCore
open RankConstruction (Query)
open RankComparison IntegralRealization.Balance
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i : Type} [Fintype i]

abbrev FiniteQuery (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (i : Type) :=
  {q : Query A p i // A.IsStepGenerated q.space}

theorem finite_dense (c : Core A p) (k : Type) [Fintype k] :
    DenseRange (fun q : FiniteQuery A p k => q.val.value) := by
  intro S
  refine closure_minimal ?_ isClosed_closure (c k S)
  rintro _ ⟨q,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε pos
  obtain ⟨U,hU,t⟩ := A.dense q.vars q.space ε pos
  let r : Query A p k := {q with space := U}
  refine ⟨r.value,⟨⟨r,hU⟩,rfl⟩,?_⟩
  have a := RealValuedLattice.rank_distance_map_le (L:=A.M.Sub q.vars) (L':=(A.res p).M.Sub q.vars)
    (A.red p).monotone (A.rank_red p) q.space U
  exact lt_of_le_of_lt ((rank_distance_image_le q.out _ _).trans ((RealValuedLattice.rel_identity_add_le_add_le _ _ _).trans a)) t

def Regular (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (f : Special A B p) :=
  ∀ k [Fintype k], ∃ φ : Layer A p k ≃o Layer B p k, ∀ X, φ X = f.app k X

theorem special_finite (c : Core A p) {f g : Special A B p}
    (a : Regular A B p f) (b : Regular A B p g)
    (h : ∀ j [Fintype j] (e : Form j), f.app j (A.red p (ev A e)) = g.app j (A.red p (ev A e))) :
    f = g := by
  refine Hom.ext fun k _ X => ?_
  obtain ⟨r,hr⟩ := a k
  obtain ⟨s,hs⟩ := b k
  have eq : r = s := by
    apply order_ext (finite_dense c k)
    rintro ⟨q,hq⟩
    obtain ⟨e,t⟩ := (terms A q.space).mp hq
    have l := h q.vars e
    rw [t] at l
    simp only [hr,hs,Query.value,Hom.app_map,Hom.app_identity,Hom.app_comap,Hom.app_eq_bot,l]
  rw [← hr,← hs,eq]

-- Each expression uses only finitely many operations. There need not be a finite list.
def OnMarks (A B : ArithmeticGaussianGeometry) (u : Triple A B) :=
  Geometric A B u.1.1 ∧ ∀ p, Regular A B p (u.1.2 p) ∧ Respects A B p (u.2 p) ∧
    ∀ i [Fintype i] (e : Form i),
      (u.1.2 p).app i (A.red p (ev A e)) = B.red p (ev B e) ∧
      (u.2 p).app i (A.realize p (ev A e)) = B.realize p (ev B e)

theorem finite_rigid (m : Minimal A) {u v : Triple A B} (a : OnMarks A B u) (b : OnMarks A B v) :
    u = v := by
  refine Prod.ext (Prod.ext (RankComparison.determined a.1 b.1) (funext fun l => ?_)) (funext fun l => ?_)
  · exact special_finite (m.1.2.1.2 l) (a.2 l).1 (b.2 l).1
      fun j _ e => ((a.2 l).2.2 j e).1.trans ((b.2 l).2.2 j e).1.symm
  · exact from_finite (m.2.2 l).1 (a.2 l).2.1 (b.2 l).2.1
      fun j _ e => ((a.2 l).2.2 j e).2.trans ((b.2 l).2.2 j e).2.symm

theorem marks {u : Triple A B} (h : Matches A B u) : OnMarks A B u := by
  refine ⟨h.1.1,fun l => ⟨(h.1.2 l).1,(h.2 l).1,fun j _ e => ?_⟩⟩
  rw [(h.1.2 l).2,(h.2 l).2,on_terms h.1.1.1]
  exact ⟨rfl,rfl⟩

theorem automatic (m : Minimal A) (exists_map : ∃ u, Embeds A B u) {v : Triple A B} :
    OnMarks A B v ↔ Embeds A B v := by
  obtain ⟨u,h⟩ := exists_map
  exact ⟨fun k => (finite_rigid m (marks h.1) k) ▸ h,fun t => marks t.1⟩

end MinimalSystems
