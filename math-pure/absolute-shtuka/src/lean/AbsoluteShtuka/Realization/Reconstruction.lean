module

public import AbsoluteShtuka.Realization.Elimination

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Construction

-- No injectivity hypothesis on the presentations.
theorem reconstruct {Q X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y] (q : Q → X) (r : Q → Y)
    (hq : DenseRange q) (hr : DenseRange r)
    (d : ∀ a b, dist (r a) (r b) = dist (q a) (q b)) :
    ∃! f : X → Y, Isometry f ∧ Function.Surjective f ∧ ∀ a, f (q a) = r a := by
  let j (x : Set.range q) := Classical.choose x.property
  have ej (x : Set.range q) : q (j x) = x.val := Classical.choose_spec x.property
  let v : Set.range q → Y := r ∘ j
  have vi : Isometry v := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (r (j x)) (r (j y)) = _
    rw [d, ej, ej]
    rfl
  have hd : Dense (Set.range q) := hq
  let f := hd.extend v
  have cf : Continuous f := (hd.uniformContinuous_extend vi.uniformContinuous).continuous
  have e (a : Q) : f (q a) = r a := by
    let x : Set.range q := ⟨q a,a,rfl⟩
    refine (hd.extend_of_ind vi.uniformContinuous x).trans ?_
    apply dist_eq_zero.mp
    change dist (r (j x)) (r a) = 0
    rw [d, ej]
    exact dist_self _
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    exact hq.induction_on₂ (p := fun x y => dist (f x) (f y) = dist x y)
      (isClosed_eq ((cf.comp continuous_fst).dist (cf.comp continuous_snd)) continuous_dist)
      (fun a b => by rw [e,e,d])
  have sur : Function.Surjective f := fun y =>
    hr.induction_on y (p := fun z => z ∈ Set.range f) iso.isClosedEmbedding.isClosed_range
      (fun a => ⟨q a,e a⟩)
  exact ⟨f, ⟨iso,sur,e⟩, fun g hg =>
    hq.equalizer hg.1.continuous cf (funext fun a => (hg.2.2 a).trans (e a).symm)⟩

open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RealValuedLattice AbsoluteShtuka.Ranks
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric

variable (p : Nat.Primes) (ι : Type) [Fintype ι]
abbrev Spaces := (omega.res p).M.Sub ι

theorem full_action :
    ∃! f : Spaces p ι → Spaces p ι, Isometry f ∧ Function.Surjective f ∧
      ∀ q : Query omega p ι, f q.value = q.twist.value := by
  have d : DenseRange (fun q : Query omega p ι => q.twist.value) := by
    intro U
    refine closure_mono ?_ (query_dense p ι U)
    rintro _ ⟨q,rfl⟩
    obtain ⟨r,rfl⟩ := Query.onto q
    exact ⟨r,rfl⟩
  exact reconstruct _ _ (query_dense p ι) d (Query.distance frobenius)

def phi : Spaces p ι → Spaces p ι := (full_action p ι).exists.choose
theorem isometric : Isometry (phi p ι) := (full_action p ι).exists.choose_spec.1
theorem bijective : Function.Bijective (phi p ι) :=
  ⟨(isometric p ι).injective, (full_action p ι).exists.choose_spec.2.1⟩

variable {p ι} {κ : Type} [Fintype κ]
theorem phi_query (q : Query omega p ι) : phi p ι q.value = q.twist.value :=
  (full_action p ι).exists.choose_spec.2.2 q

theorem phi_red (S : omega.M.Sub ι) : phi p ι (omega.red p S) = omega.red p S := by
  classical
  let q : Query omega p ι := {vars := ι, eqs := ι, space := S, out := 1, eqn := 0}
  have h : q.twist = q := by
    simp only [Query.twist, q, Matrix.map_zero (fun x : AlgebraicClosureZMod p => x ^ p.val) (zero_pow p.property.ne_zero),
      Matrix.map_one (fun x : AlgebraicClosureZMod p => x ^ p.val) (zero_pow p.property.ne_zero) (one_pow p.val)]
  have e := phi_query q
  rw [h] at e
  simpa only [q, Query.value, Sub.comap_submodule_eq_top, inf_top_eq, Sub.matrix_eq_s] using e

theorem phi_map (t : Matrix κ ι (AlgebraicClosureZMod p)) (U : Spaces p ι) :
    phi p κ (U.map t) = (phi p ι U).map (t.map fun x => x ^ p.val) := by
  have cont {i k : Type} [Fintype i] [Fintype k] (s : Matrix k i (AlgebraicClosureZMod p)) :
      Continuous (fun V : Spaces p i => V.map s) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
      rw [NNReal.coe_one, one_mul]; exact rank_distance_image_le (M := (omega.res p).M) s x y)).continuous
  refine (query_dense p ι).induction_on U (p := fun V =>
      phi p κ (V.map t) = (phi p ι V).map (t.map fun x => x ^ p.val))
    (isClosed_eq ((isometric p κ).continuous.comp (cont t))
      ((cont _).comp (isometric p ι).continuous)) ?_
  intro q
  let r : Query omega p κ :=
    {vars := q.vars, eqs := q.eqs, space := q.space, out := t * q.out, eqn := q.eqn}
  rw [phi_query q, show q.value.map t = r.value from Sub.h_identity .., phi_query r]
  let : Fact p.val.Prime := ⟨p.property⟩
  have m : (t * q.out).map (· ^ p.val) = t.map (· ^ p.val) * q.out.map (· ^ p.val) :=
    Matrix.map_mul (f := _root_.frobenius (AlgebraicClosureZMod p) p.val)
  simp only [r, Query.twist, Query.value, m]
  exact (Sub.h_identity _ _ _).symm

#print axioms reconstruct
#print axioms full_action
#print axioms phi_red
#print axioms phi_map
end AbsoluteShtuka.Construction
