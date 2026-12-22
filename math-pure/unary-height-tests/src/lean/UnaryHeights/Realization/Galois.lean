module

public import UnaryHeights.Realization.Orbits

@[expose] public section

noncomputable section
namespace IntegralRealization.GaloisAction
open RankConstruction GaussianModel ArithmeticProofFramework ArithmeticProofFramework.BasisTensorProductTheory ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem Matrix
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev GroupAt (l : Nat.Primes) := AlgebraicClosureZMod l ≃+* AlgebraicClosureZMod l
variable (g : GroupAt p)

theorem on_matrix (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : omega.M.Sub ι) :
    test omega p (t.map g) S = test omega p t S := by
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
  obtain ⟨j,hj⟩ := (embeddings F.val).surjective (a.comp F.val)
  have h (u : Matrix κ ι (AlgebraicClosureZMod p)) :
      test omega p (u.map (· ^ Fintype.card (ZMod p.val))) S = test omega p u S := by
    rw [ZMod.card]
    exact GaussianModel.frobenius p u S
  change test omega p (s.map (a.comp F.val)) S = _
  rw [← hj]
  exact iterates (M := (omega.res p).M) F.val (omega.red p S) h s j.val

def twist (q : Query omega p ι) : Query omega p ι :=
  {q with out := q.out.map g, eqn := q.eqn.map g}

theorem rank (q : Query omega p ι) :
    FiniteMassSubmoduleSystem.rank (M := (omega.res p).M) (twist g q).value =
    FiniteMassSubmoduleSystem.rank (M := (omega.res p).M) q.value := by
  unfold Query.value
  rw [sub_eq_matrix,sub_eq_matrix]
  have h := on_matrix g (fromRows q.out q.eqn) q.space
  rw [fromRows_map] at h
  exact congrArg₂ (· - ·) h (on_matrix g q.eqn q.space)

theorem distance (q r : Query omega p ι) :
    dist (twist g q).value (twist g r).value = dist q.value r.value := by
  have h : twist g (q.combine r) = (twist g q).combine (twist g r) := by
    simp only [Query.combine,twist,fromCols_map,fromBlocks_map,Matrix.map_zero g (map_zero g)]
    rfl
  have b := rank g (q.combine r)
  rw [h,Query.value_combine,Query.value_combine] at b
  have e := rank_sup_add_rank_inf (M := (omega.res p).M) (twist g q).value (twist g r).value
  rw [b,rank,rank] at e
  change RealValuedLattice.rankDistance (L := (omega.res p).M.Sub ι) _ _ = RealValuedLattice.rankDistance _ _
  simp only [RealValuedLattice.rankDistance,sub_card_eq,b]
  linarith [rank_sup_add_rank_inf (M := (omega.res p).M) q.value r.value]

omit [Fintype ι] in
theorem comp_twist (f : GroupAt p) (q : Query omega p ι) :
    twist (g * f) q = twist g (twist f q) := rfl

omit [Fintype ι] in
theorem inverse (q : Query omega p ι) : twist g (twist g.symm q) = q := by
  simp [twist, Matrix.map_map,Function.comp_def]
  rfl

variable (ι) in
theorem extend :
    ∃! f : Spaces p ι → Spaces p ι, Isometry f ∧ Function.Surjective f ∧
      ∀ q : Query omega p ι, f q.value = (twist g q).value := by
  have d : DenseRange (fun q : Query omega p ι => (twist g q).value) := by
    intro U
    refine closure_mono ?_ (query_dense p ι U)
    rintro _ ⟨q,rfl⟩
    exact ⟨twist g.symm q,congrArg Query.value (inverse g q)⟩
  exact reconstruct _ _ (query_dense p ι) d (distance g)

def act (i : Type) [Fintype i] := (extend i g).exists.choose
theorem iso : Isometry (act g ι) := (extend ι g).exists.choose_spec.1
theorem at_query (q : Query omega p ι) : act g ι q.value = (twist g q).value :=
  (extend ι g).exists.choose_spec.2.2 q

theorem mul (f : GroupAt p) : act (g * f) ι = act g ι ∘ act f ι := by
  refine (query_dense p ι).equalizer (iso _).continuous
    ((iso _).continuous.comp (iso _).continuous) (funext fun q => ?_)
  simp only [Function.comp_apply,at_query,comp_twist]

theorem unit : act (1 : GroupAt p) ι = id := by
  refine (query_dense p ι).equalizer (iso _).continuous continuous_id (funext fun q => ?_)
  simp only [Function.comp_apply,at_query,id_eq]
  rfl

theorem frob : act (StreamModel.sigma p) ι = phi p ι := by
  refine (query_dense p ι).equalizer (iso _).continuous (isometric _ _).continuous (funext fun q => ?_)
  simp only [Function.comp_apply,at_query,phi_query]
  rfl

theorem support (q : Query omega p ι) :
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

theorem continuity (U : Spaces p ι) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Set (AlgebraicClosureZMod p), S.Finite ∧ ∀ g f : GroupAt p, Set.EqOn g f S →
      dist (act g ι U) (act f ι U) < ε := by
  obtain ⟨q,hq⟩ := (query_dense p ι).exists_dist_lt U (half_pos he)
  obtain ⟨S,fin,h⟩ := support q
  refine ⟨S,fin,fun g f e => ?_⟩
  refine (dist_triangle _ (act g ι q.value) _).trans_lt ?_
  rw [(iso g).dist_eq,h g f e,(iso f).dist_eq,dist_comm q.value U]
  exact (add_lt_add hq hq).trans_eq (add_halves ε)

theorem reduction (S : omega.M.Sub ι) : act g ι (omega.red p S) = omega.red p S := by
  classical
  let q : Query omega p ι := {vars := ι, eqs := ι, space := S, out := 1, eqn := 0}
  have h : twist g q = q := by
    simp only [twist,q,Matrix.map_zero g (map_zero g),Matrix.map_one g (map_zero g) (map_one g)]
  have e := at_query g q
  rw [h] at e
  simpa only [q,Query.value,Sub.comap_submodule_eq_top,inf_top_eq,Sub.matrix_eq_s] using e

theorem matrix (t : Matrix κ ι (AlgebraicClosureZMod p)) (U : Spaces p ι) :
    act g κ (U.map t) = (act g ι U).map (t.map g) := by
  have cont {i k : Type} [Fintype i] [Fintype k] (s : Matrix k i (AlgebraicClosureZMod p)) :
      Continuous (fun V : Spaces p i => V.map s) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
      rw [NNReal.coe_one, one_mul]; exact rank_distance_image_le (M := (omega.res p).M) s x y)).continuous
  refine (query_dense p ι).induction_on U (p := fun V =>
      act g κ (V.map t) = (act g ι V).map (t.map g))
    (isClosed_eq ((iso g).continuous.comp (cont t))
      ((cont _).comp (iso g).continuous)) ?_
  intro q
  let r : Query omega p κ :=
    {vars := q.vars, eqs := q.eqs, space := q.space, out := t * q.out, eqn := q.eqn}
  rw [at_query g q,show q.value.map t = r.value from Sub.h_identity ..,at_query g r]
  have m : (t * q.out).map g = t.map g * q.out.map g := Matrix.map_mul (f := g)
  simp only [r,twist,Query.value,m]
  exact (Sub.h_identity _ _ _).symm

theorem ordered (U V : Spaces p ι) : act g ι U ≤ act g ι V ↔ U ≤ V := by
  have e : act g ι ⊥ = ⊥ := by rw [← omega.red_eq_bot p,reduction]
  exact preserve_order (iso g) e U V

theorem pre (t : Matrix κ ι (AlgebraicClosureZMod p)) (V : Spaces p κ) :
    act g ι (V.comap t) = (act g κ V).comap (t.map g) := by
  apply eq_of_forall_le_iff
  intro X
  obtain ⟨U,rfl⟩ := (extend ι g).exists.choose_spec.2.1 X
  change act g ι U ≤ _ ↔ act g ι U ≤ _
  rw [ordered, ← Sub.comap_submodule_iff, ← Sub.comap_submodule_iff,← matrix, ordered]

def column (a : AlgebraicClosureZMod p) : Matrix Bool Unit (AlgebraicClosureZMod p) :=
  Matrix.of (fun b _ => if b then a else 1)

def line (a : AlgebraicClosureZMod p) : Spaces p Bool :=
  Sub.map (column a) (⊤ : Spaces p Unit)

theorem line_injective : Function.Injective (line (p := p)) := by
  have pos : ∃ v : (omega.res p).M.W, v ≠ 0 := by
    by_contra! all_zero
    have collapse : (⊤ : Spaces p Unit) = ⊥ :=
      bot_unique (fun x _ => funext fun i => all_zero (x i))
    have m : FiniteMassSubmoduleSystem.rank (M := (omega.res p).M) (⊤ : Spaces p Unit) = 1 := (omega.res p).mass
    rw [collapse,FiniteMassSubmoduleSystem.rank_bot] at m
    exact zero_ne_one m
  obtain ⟨v,hv⟩ := pos
  intro a b eq
  let x := fun _ : Unit => v
  have mem : arithmeticAction _ (column a) x ∈ (line a).val :=
    ⟨x,Submodule.mem_top,rfl⟩
  rw [eq] at mem
  obtain ⟨y,_,e⟩ := mem
  have k : y () = v := by simpa [arithmetic_action_eq_sum,column,x] using congrFun e false
  have r : b • v = a • v := by simpa [arithmetic_action_eq_sum,column,x,k] using congrFun e true
  exact smul_left_injective _ hv r.symm

theorem line_action (a : AlgebraicClosureZMod p) : act g Bool (line a) = line (g a) := by
  have e : act g Unit ⊤ = ⊤ := by rw [← omega.red_eq_top p,reduction]
  have c : (column a).map g = column (g a) := by
    ext b i
    cases b <;> simp [column]
  rw [line,matrix,e,c]
  rfl

theorem faithful : Function.Injective (fun g : GroupAt p => act g Bool) := by
  intro g f h
  ext a
  have e := congrFun h (line a)
  change act g Bool _ = act f Bool _ at e
  rw [line_action,line_action] at e
  exact line_injective e

end IntegralRealization.GaloisAction
