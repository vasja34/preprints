module

public import AbsoluteShtuka.Realization.OmegaPrime

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Coefficients
open ArithmeticProofFramework ArithmeticProofFramework.BasisTensorProductTheory ArithmeticProofFramework.FiniteMassSubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Ranks AbsoluteShtuka.Realization Function Matrix
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem query_dense (p : Nat.Primes) (ι : Type) [Fintype ι] :
    DenseRange (Query.value (A := omegaPrime) (p := p) (κ := ι)) := core_dense p

theorem phi_query (q : Query omegaPrime p ι) :
    subspaceFrobenius p ι q.value = q.twist.value :=
  formula (g:=subspaceFrobenius p) (fun _ _ _ _ => natural p) (fun _ _ => fixes_reductions p) q

def test (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : A.M.Sub ι) :=
  rank (M:=(A.res p).M) ((A.red p S).map t)

theorem matrix_period (t : Matrix κ ι (AlgebraicClosureZMod p)) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j, (t i j) ^ (p.val ^ d) = t i j := by
  let : Fact p.val.Prime := ⟨p.2⟩
  let L := AlgebraicClosure (ZMod p.val)
  obtain ⟨F,_,s,-,rfl⟩ := exists_matrix_over_finite_subextension t (⊥ : IntermediateField (ZMod p.val) L)
  let : Finite F := Module.finite_of_finite (ZMod p.val)
  let := Fintype.ofFinite F
  refine ⟨Module.finrank (ZMod p.val) F,Module.finrank_pos,fun i j => ?_⟩
  have h : Fintype.card F = p.val ^ Module.finrank (ZMod p.val) F := by
    rw [Module.card_eq_pow_finrank (K := ZMod p.val),ZMod.card]
  rw [Matrix.map_apply,← map_pow,← h,FiniteField.pow_card]

def conjugate (q : Query omegaPrime p ι) (n : ℕ) : Query omegaPrime p ι :=
  {q with out := q.out.map (· ^ (p.val ^ n)), eqn := q.eqn.map (· ^ (p.val ^ n))}

theorem iterate_query (q : Query omegaPrime p ι) (n : ℕ) :
    (subspaceFrobenius p ι)^[n] q.value = (conjugate q n).value := by
  induction n with
  | zero => simp [conjugate]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,phi_query]
    simp [conjugate,Query.twist,pow_succ,← pow_mul,Matrix.map_map,Function.comp_def]
    rfl

theorem periodic (q : Query omegaPrime p ι) :
    ∃ d : ℕ, 0 < d ∧ IsPeriodicPt (subspaceFrobenius p ι) d q.value := by
  obtain ⟨d,hd,e⟩ := matrix_period (Matrix.fromRows q.out q.eqn)
  have a : q.out.map (· ^ (p.val ^ d)) = q.out := by
    ext i j
    exact e (.inl i) j
  have b : q.eqn.map (· ^ (p.val ^ d)) = q.eqn := by
    ext i j
    exact e (.inr i) j
  refine ⟨d,hd,?_⟩
  change (subspaceFrobenius p ι)^[d] q.value = _
  rw [iterate_query,conjugate,a,b]

abbrev GroupAt (l : Nat.Primes) := AlgebraicClosureZMod l ≃+* AlgebraicClosureZMod l
variable (g : GroupAt p)

theorem on_matrix (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : omegaPrime.M.Sub ι) :
    test omegaPrime p (t.map g) S = test omegaPrime p t S := by
  let : Fact p.val.Prime := ⟨p.2⟩
  let L := AlgebraicClosure (ZMod p.val)
  let a : L →ₐ[ZMod p.val] L :=
    { g.toRingHom with
      commutes' := by
        intro x
        change g (algebraMap _ _ x) = _
        rw [← ZMod.natCast_zmod_val x]
        simp only [map_natCast] }
  obtain ⟨F,_,s,-,rfl⟩ := exists_matrix_over_finite_subextension t (⊥ : IntermediateField (ZMod p.val) L)
  obtain ⟨j,hj⟩ := (listing F).surjective (a.comp F.val)
  have h (u : Matrix κ ι (AlgebraicClosureZMod p)) :
      test omegaPrime p (u.map (· ^ Fintype.card (ZMod p.val))) S = test omegaPrime p u S := by
    rw [ZMod.card]
    exact omega_valid p u S
  change test omegaPrime p (s.map (a.comp F.val)) S = _
  rw [← hj]
  exact conjugate_rank F (omegaPrime.res p).M (omegaPrime.red p S) h s j.val

def twist (q : Query omegaPrime p ι) : Query omegaPrime p ι :=
  {q with out := q.out.map g, eqn := q.eqn.map g}

theorem rank (q : Query omegaPrime p ι) :
    FiniteMassSubmoduleSystem.rank (M := (omegaPrime.res p).M) (twist g q).value =
    FiniteMassSubmoduleSystem.rank (M := (omegaPrime.res p).M) q.value := by
  unfold Query.value
  rw [sub_eq_matrix,sub_eq_matrix]
  have h := on_matrix g (fromRows q.out q.eqn) q.space
  rw [fromRows_map] at h
  exact congrArg₂ (· - ·) h (on_matrix g q.eqn q.space)

theorem distance (q r : Query omegaPrime p ι) :
    dist (twist g q).value (twist g r).value = dist q.value r.value := by
  have h : twist g (q.combine r) = (twist g q).combine (twist g r) := by
    simp only [Query.combine,twist,fromCols_map,fromBlocks_map,Matrix.map_zero g (map_zero g)]
    rfl
  have b := rank g (q.combine r)
  rw [h,Query.value_combine,Query.value_combine] at b
  have e := rank_sup_add_rank_inf (M := (omegaPrime.res p).M) (twist g q).value (twist g r).value
  rw [b,rank,rank] at e
  change RealValuedLattice.rankDistance (L := (omegaPrime.res p).M.Sub ι) _ _ = RealValuedLattice.rankDistance _ _
  simp only [RealValuedLattice.rankDistance,sub_card_eq,b]
  linarith [rank_sup_add_rank_inf (M := (omegaPrime.res p).M) q.value r.value]

omit [Fintype ι] in
theorem comp_twist (f : GroupAt p) (q : Query omegaPrime p ι) :
    twist (g * f) q = twist g (twist f q) := rfl

omit [Fintype ι] in
theorem inverse (q : Query omegaPrime p ι) : twist g (twist g.symm q) = q := by
  simp [twist, Matrix.map_map,Function.comp_def]
  rfl

variable (ι) in
theorem extend :
    ∃! f : Bundle p ι → Bundle p ι, Isometry f ∧ Function.Surjective f ∧
      ∀ q : Query omegaPrime p ι, f q.value = (twist g q).value := by
  have d : DenseRange (fun q : Query omegaPrime p ι => (twist g q).value) := by
    intro U
    refine closure_mono ?_ (query_dense p ι U)
    rintro _ ⟨q,rfl⟩
    exact ⟨twist g.symm q,congrArg Query.value (inverse g q)⟩
  exact Construction.reconstruct _ _ (query_dense p ι) d (distance g)

def act (i : Type) [Fintype i] := (extend i g).exists.choose
theorem iso : Isometry (act g ι) := (extend ι g).exists.choose_spec.1
theorem at_query (q : Query omegaPrime p ι) : act g ι q.value = (twist g q).value :=
  (extend ι g).exists.choose_spec.2.2 q

theorem mul (f : GroupAt p) : act (g * f) ι = act g ι ∘ act f ι := by
  refine (query_dense p ι).equalizer (iso _).continuous
    ((iso _).continuous.comp (iso _).continuous) (funext fun q => ?_)
  simp only [Function.comp_apply,at_query,comp_twist]

theorem unit : act (1 : GroupAt p) ι = id := by
  refine (query_dense p ι).equalizer (iso _).continuous continuous_id (funext fun q => ?_)
  simp only [Function.comp_apply,at_query,id_eq]
  rfl

theorem frob : act (sigma p) ι = subspaceFrobenius p ι := by
  refine (query_dense p ι).equalizer (iso _).continuous (Isometry.of_dist_eq (AbsoluteShtuka.Realization.length p)).continuous (funext fun q => ?_)
  simp only [Function.comp_apply,at_query,phi_query]
  rfl

#print axioms on_matrix
theorem support (q : Query omegaPrime p ι) :
    ∃ S : Set (AlgebraicClosureZMod p), S.Finite ∧ ∀ g f : GroupAt p,
      Set.EqOn g f S → act g ι q.value = act f ι q.value := by
  let a := fun i : ι × q.vars => q.out i.1 i.2
  let b := fun i : q.eqs × q.vars => q.eqn i.1 i.2
  refine ⟨Set.range a ∪ Set.range b,(Set.finite_range a).union (Set.finite_range b),?_⟩
  intro g f h
  have e : q.out.map g = q.out.map f := by
    ext i j
    exact h (show q.out i j ∈ Set.range a ∪ Set.range b from Or.inl ⟨(i,j),rfl⟩)
  have b' : q.eqn.map g = q.eqn.map f := by
    ext i j
    exact h (show q.eqn i j ∈ Set.range a ∪ Set.range b from Or.inr ⟨(i,j),rfl⟩)
  rw [at_query,at_query,twist,twist,e,b']

theorem continuity (U : Bundle p ι) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Set (AlgebraicClosureZMod p), S.Finite ∧ ∀ g f : GroupAt p, Set.EqOn g f S →
      dist (act g ι U) (act f ι U) < ε := by
  obtain ⟨q,hq⟩ := (query_dense p ι).exists_dist_lt U (half_pos he)
  obtain ⟨S,fin,h⟩ := support q
  refine ⟨S,fin,fun g f e => ?_⟩
  refine (dist_triangle _ (act g ι q.value) _).trans_lt ?_
  rw [(iso g).dist_eq,h g f e,(iso f).dist_eq,dist_comm q.value U]
  exact (add_lt_add hq hq).trans_eq (add_halves ε)


#print axioms periodic
#print axioms extend
#print axioms mul
#print axioms unit
#print axioms frob
#print axioms continuity
end AbsoluteShtuka.Coefficients
