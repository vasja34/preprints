module

public import UnaryHeights.Construction.Rigidity

@[expose] public section

noncomputable section
namespace GaussianModel
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RealValuedLattice Arithmetic.AllDegreesForm
open RankConstruction (Query amplify twin proj incl comp_ext pair_proj incl_proj swap)

abbrev thin (p : Nat.Primes) : Packet p := residueData omega p
abbrev thick (p : Nat.Primes) : Packet p := residueData (amplify omega) p
variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]

@[ext] structure Operator (b : Packet p) where
  run : ∀ ι [Fintype ι], b.res.M.Sub ι ≃o b.res.M.Sub ι
  dim : ∀ ι [Fintype ι] (U : b.res.M.Sub ι),
    FiniteMassSubmoduleSystem.rank (M := b.res.M) (run ι U) = FiniteMassSubmoduleSystem.rank (M := b.res.M) U
  red : ∀ ι [Fintype ι] (S : omega.M.Sub ι), run ι (b.red S) = b.red S
  step : ∀ x a, run Unit ((b.res.F x).step a) = (b.res.F x).step a
  move : ∀ g ι [Fintype ι] (U : b.res.M.Sub ι),
    run ι ((b.res.act.hom g).app ι U) = (b.res.act.hom g).app ι (run ι U)
  image : ∀ {i k : Type} [Fintype i] [Fintype k] (t : Matrix k i (AlgebraicClosureZMod p)) (U : b.res.M.Sub i),
    run k (U.map t) = (run i U).map (t.map fun x => x ^ p.val)
  pre : ∀ {i k : Type} [Fintype i] [Fintype k] (t : Matrix k i (AlgebraicClosureZMod p)) (V : b.res.M.Sub k),
    run i (V.comap t) = (run k V).comap (t.map fun x => x ^ p.val)

def canonical (p : Nat.Primes) : Operator (thin p) where
  run := latticeFrob p
  dim _ _ := phi_dim
  red _ _ := phi_red
  step := phi_step
  move _ _ _ := phi_move _
  image := phi_map
  pre := phi_pre

attribute [local instance] RealValuedLattice.metricSpaceInProof

theorem operator_unique (p : Nat.Primes) (f : Operator (thin p)) : f = canonical p := by
  apply Operator.ext
  funext i inst
  apply OrderIso.ext
  have iso : Isometry (f.run i) := by
    apply Isometry.of_dist_eq
    intro x y
    change FiniteMassSubmoduleSystem.rank (M := (thin p).res.M) (f.run i x ⊔ f.run i y) -
      FiniteMassSubmoduleSystem.rank (M := (thin p).res.M) (f.run i x ⊓ f.run i y) = _
    rw [← map_sup, ← map_inf, f.dim, f.dim]
    rfl
  have eval : ∀ q : Query omega p i, f.run i q.value = q.twist.value := by
    intro q
    change f.run i (((thin p).red q.space ⊓ Sub.comap q.eqn ⊥).map q.out) = _
    rw [f.image, map_inf, f.red, f.pre, map_bot]
    rfl
  exact (full_action p i).unique ⟨iso, (f.run i).surjective, eval⟩ (full_action p i).exists.choose_spec

abbrev M (p : Nat.Primes) := (omega.res p).M
abbrev Pair (p : Nat.Primes) (ι : Type) := (twin (M p)).Sub ι
def pairOf (x : Bool → Spaces p ι) : Pair p ι :=
  productSubmodulesSub (M := fun _ : Bool => (M p).toSubmoduleSystem) x

theorem component (x : Bool → Spaces p ι) (b : Bool) :
    (proj (M p) b).app ι (pairOf x) = x b :=
  (exists_component_hom (N := fun _ : Bool => (M p).toSubmoduleSystem) b).choose_spec ι x

def paired (p : Nat.Primes) (ι : Type) [Fintype ι] (e : Bool ≃ Bool) (U : Pair p ι) : Pair p ι :=
  pairOf (p := p) fun b => phi p ι ((proj (M p) (e b)).app ι U)

theorem at_bit (e : Bool ≃ Bool) (b : Bool) (U : Pair p ι) :
    (proj (M p) b).app ι (paired p ι e U) = phi p ι ((proj (M p) (e b)).app ι U) :=
  component _ b

theorem pair_order (U V : Pair p ι) :
    U ≤ V ↔ ∀ b, (proj (M p) b).app ι U ≤ (proj (M p) b).app ι V := by
  refine ⟨fun h b => (proj (M p) b).mono h, fun h => inf_eq_left.mp ?_⟩
  apply comp_ext
  intro b
  rw [Hom.app_identity,inf_eq_left.mpr (h b)]

def pairIso (p : Nat.Primes) (ι : Type) [Fintype ι] (e : Bool ≃ Bool) : Pair p ι ≃o Pair p ι where
  toFun := paired p ι e
  invFun U := pairOf (p := p) fun b => (latticeFrob p ι).symm ((proj (M p) (e.symm b)).app ι U)
  left_inv U := by
    apply comp_ext
    intro b
    rw [component, at_bit, e.apply_symm_apply]
    exact (latticeFrob p ι).symm_apply_apply _
  right_inv U := by
    apply comp_ext
    intro b
    rw [at_bit,component,e.symm_apply_apply]
    exact (latticeFrob p ι).apply_symm_apply _
  map_rel_iff' := by
    intro U V
    change paired p ι e U ≤ paired p ι e V ↔ U ≤ V
    rw [pair_order, pair_order U V]
    simp only [at_bit, phi_order]
    symm; exact e.surjective.forall

theorem on_diagonal (e : Bool ≃ Bool) (U : Spaces p ι) (h : phi p ι U = U) :
    pairIso p ι e ((incl (M p)).app ι U) = (incl (M p)).app ι U := by
  apply comp_ext
  intro b
  change (proj (M p) b).app ι (paired p ι e _) = _
  rw [at_bit, incl_proj,incl_proj,h]

theorem proj_pair (e : Bool ≃ Bool) (b : Bool) (U : Pair p ι) :
    (proj (M p) b).app ι (pairIso p ι e U) = phi p ι ((proj (M p) (e b)).app ι U) :=
  at_bit e b U

def pairedOperator (p : Nat.Primes) (e : Bool ≃ Bool) : Operator (thick p) where
  run i _ := pairIso p i e
  dim i _ U := by
    change Pair p i at U
    change FiniteMassSubmoduleSystem.rank (M := twin (M p)) (pairIso p i e U) = FiniteMassSubmoduleSystem.rank (M := twin (M p)) U
    rw [RankConstruction.mean, RankConstruction.mean, proj_pair, proj_pair, phi_dim, phi_dim]
    have h := e.sum_comp (fun b => FiniteMassSubmoduleSystem.rank (M := M p) ((proj (M p) b).app i U))
    rw [Fintype.sum_bool,Fintype.sum_bool] at h
    exact congrArg (· / 2) h
  red i _ S := on_diagonal e (omega.red p S) (phi_red S)
  step x a := on_diagonal e (((omega.res p).F x).step a) (phi_step x a)
  move g i _ U := by
    change Pair p i at U
    let act := (omega.res p).act.hom g
    let m := RankConstruction.liftPair (M p) id act
    change pairIso p i e (m.app i U) = m.app i (pairIso p i e U)
    apply comp_ext
    intro b
    unfold m
    rw [proj_pair, pair_proj, pair_proj, proj_pair]
    exact phi_move g _
  image := by
    intro i k _ _ t U
    change Pair p i at U
    change pairIso p k e (U.map t) = (pairIso p i e U).map _
    apply comp_ext
    intro b
    rw [proj_pair, Hom.app_map, Hom.app_map, proj_pair, phi_map]
  pre := by
    intro i k _ _ t V
    change Pair p k at V
    change pairIso p i e (V.comap t) = (pairIso p k e V).comap _
    apply comp_ext
    intro b
    rw [proj_pair, Hom.app_comap, Hom.app_comap, proj_pair, phi_pre]

theorem distinct (p : Nat.Primes) :
    pairedOperator p (Equiv.refl Bool) ≠ pairedOperator p (Equiv.swap true false) := by
  intro h
  obtain ⟨U,ne⟩ := RankConstruction.moved (M p) (omega.res p).mass
  have eq := congrArg (fun a : Operator (thick p) => a.run Unit U) h
  change pairIso p Unit (Equiv.refl Bool) U = pairIso p Unit (Equiv.swap true false) U at eq
  apply ne
  apply comp_ext
  intro b
  have e := congrArg ((proj (M p) b).app Unit) eq
  rw [proj_pair,proj_pair] at e
  have z := (bijective p Unit).1 e
  rw [RankConstruction.swap,pair_proj,Hom.app_eq_a]
  cases b <;> exact z.symm

theorem operator_iff (p : Nat.Primes) (b : Bool) :
    Nonempty (Operator (select p b)) ∧ (Subsingleton (Operator (select p b)) ↔ b = false) := by
  cases b
  · exact ⟨⟨canonical p⟩, fun _ => rfl, fun _ => ⟨fun x y =>
        (operator_unique p x).trans (operator_unique p y).symm⟩⟩
  · exact ⟨⟨pairedOperator p (Equiv.refl Bool)⟩, fun h => (distinct p (h.elim _ _)).elim,
        fun h => (Bool.false_ne_true h.symm).elim⟩

end GaussianModel
