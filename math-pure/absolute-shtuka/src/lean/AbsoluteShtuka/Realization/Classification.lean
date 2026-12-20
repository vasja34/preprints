module

public import AbsoluteShtuka.Realization.Laws
public import AbsoluteShtuka.Realization.Alternatives

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Construction
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RealValuedLattice AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric

abbrev System := ∀ p : Nat.Primes, Packet p
def model (r : System) := normalize (assemble seed (chart seed) r)
variable (r : System) (p : Nat.Primes)
abbrev Target (ι : Type) := (model r |>.res p).M.Sub ι

def Profile : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : omega.M.Sub ι),
    rank (M := ((model r).res p).M) (((model r).red p S).map t) =
    rank (M := (omega.res p).M) ((omega.red p S).map t)

variable {p} {ι κ : Type} [Fintype ι] [Fintype κ]
def send (q : Query omega p ι) : Query (model r) p ι :=
  {vars := q.vars, eqs := q.eqs, space := q.space, out := q.out, eqn := q.eqn}

theorem target_dense (gen : Generated (model r) p) (ι : Type) [Fintype ι] :
    DenseRange (fun q : Query omega p ι => (send r q).value) := by
  intro U
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨V,h,d⟩ := gen ι U ε he
  obtain ⟨q,rfl⟩ := eliminate (A := model r) (p := p) (fun _ _ => rfl) h
  exact ⟨_,⟨{vars := q.vars, eqs := q.eqs, space := q.space, out := q.out, eqn := q.eqn},rfl⟩,d⟩

variable {r}
theorem send_rank (profile : Profile r p) (q : Query omega p ι) :
    rank (M := ((model r).res p).M) (send r q).value =
    rank (M := (omega.res p).M) q.value := by
  unfold Query.value
  rw [sub_eq_matrix, sub_eq_matrix]
  exact congrArg₂ (· - ·) (profile (Matrix.fromRows q.out q.eqn) q.space) (profile q.eqn q.space)

theorem send_distance (profile : Profile r p) (q k : Query omega p ι) :
    dist (send r q).value (send r k).value = dist q.value k.value := by
  have join := send_rank profile (q.combine k)
  rw [show send r (q.combine k) = (send r q).combine (send r k) from rfl,
    Query.value_combine, Query.value_combine] at join
  have law := rank_sup_add_rank_inf (M := ((model r).res p).M) (send r q).value (send r k).value
  rw [join,send_rank profile,send_rank profile] at law
  change rankDistance (L := Target r p ι) _ _ = rankDistance (L := Spaces p ι) _ _
  simp only [rankDistance, sub_card_eq, join]
  linarith [rank_sup_add_rank_inf (M := (omega.res p).M) q.value k.value]

variable (gen : Generated (model r) p) (prof : Profile r p)
include gen prof in
theorem comparison (ι : Type) [Fintype ι] :
    ∃! f : Spaces p ι → Target r p ι, Isometry f ∧ Function.Surjective f ∧
      ∀ q : Query omega p ι, f q.value = (send r q).value :=
  reconstruct _ _ (query_dense p ι) (target_dense r gen ι) (send_distance prof)

def cmp (gen : Generated (model r) p) (prof : Profile r p) (ι : Type) [Fintype ι] :=
  (comparison gen prof ι).exists.choose

theorem eval_query (q : Query omega p ι) :
    cmp gen prof ι q.value = (send r q).value := (comparison gen prof ι).exists.choose_spec.2.2 q
theorem cmp_iso (ι : Type) [Fintype ι] :
    Isometry (cmp gen prof ι) := (comparison gen prof ι).exists.choose_spec.1
theorem cmp_sur (ι : Type) [Fintype ι] :
    Function.Surjective (cmp gen prof ι) := (comparison gen prof ι).exists.choose_spec.2.1
theorem cmp_red (S : omega.M.Sub ι) : cmp gen prof ι (omega.red p S) = (model r).red p S := by
  classical
  let q : Query omega p ι := {vars := ι, eqs := ι, space := S, out := 1, eqn := 0}
  have e := eval_query gen prof q
  change cmp gen prof ι (((omega.red p S) ⊓ Sub.comap (0 : Matrix ι ι (AlgebraicClosureZMod p)) ⊥).map
    (1 : Matrix ι ι (AlgebraicClosureZMod p))) =
    (((model r).red p S) ⊓ Sub.comap (0 : Matrix ι ι (AlgebraicClosureZMod p)) ⊥).map
      (1 : Matrix ι ι (AlgebraicClosureZMod p)) at e
  simpa only [Sub.comap_submodule_eq_top,inf_top_eq,Sub.matrix_eq_s] using e
theorem cmp_zero : cmp gen prof ι ⊥ = ⊥ := by
  rw [← omega.red_eq_bot p, cmp_red]
  exact (model r).red_eq_bot p

theorem cmp_order (U V : Spaces p ι) :
    cmp gen prof ι U ≤ cmp gen prof ι V ↔ U ≤ V :=
  preserve_order (cmp_iso gen prof ι) (cmp_zero gen prof) U V

def cmpEquiv (gen : Generated (model r) p) (prof : Profile r p) (ι : Type) [Fintype ι] :
    Spaces p ι ≃o Target r p ι :=
  ⟨Equiv.ofBijective _ ⟨(cmp_iso gen prof ι).injective,cmp_sur gen prof ι⟩,cmp_order gen prof _ _⟩

theorem cmp_map (t : Matrix κ ι (AlgebraicClosureZMod p)) (U : Spaces p ι) :
    cmp gen prof κ (U.map t) = (cmp gen prof ι U).map t := by
  have cont (M : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod p)) : Continuous (fun V : M.Sub ι => V.map t) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
      rw [NNReal.coe_one,one_mul]; exact rank_distance_image_le (M := M) t x y)).continuous
  refine (query_dense p ι).induction_on U (p := fun V =>
      cmp gen prof κ (V.map t) = (cmp gen prof ι V).map t)
    (isClosed_eq ((cmp_iso gen prof κ).continuous.comp (cont _))
      ((cont _).comp (cmp_iso gen prof ι).continuous)) ?_
  intro q
  let k : Query omega p κ :=
    {vars := q.vars, eqs := q.eqs, space := q.space, out := t * q.out, eqn := q.eqn}
  rw [eval_query, show q.value.map t = k.value from Sub.h_identity .., eval_query]
  exact (Sub.h_identity _ _ _).symm

theorem cmp_pre (t : Matrix κ ι (AlgebraicClosureZMod p)) (V : Spaces p κ) :
    cmp gen prof ι (V.comap t) = (cmp gen prof κ V).comap t := by
  apply eq_of_forall_le_iff
  intro X
  obtain ⟨U,rfl⟩ := cmp_sur gen prof ι X
  rw [cmp_order, ← Sub.comap_submodule_iff, ← Sub.comap_submodule_iff, ← cmp_map, cmp_order]

def arrow (gen : Generated (model r) p) (prof : Profile r p) : Arrow omega (model r) p where
  app ι _ :=
    let e := cmpEquiv gen prof ι
    { toFun := e, map_sup' := e.map_sup, map_inf' := e.map_inf
      map_top' := e.map_top, map_bot' := e.map_bot }
  app_map := cmp_map gen prof
  app_comap := cmp_pre gen prof

#print axioms comparison
#print axioms cmp_map
#print axioms arrow
end AbsoluteShtuka.Construction
