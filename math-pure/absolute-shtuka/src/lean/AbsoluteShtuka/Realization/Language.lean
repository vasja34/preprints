module

public import AbsoluteShtuka.Realization.MatrixLift

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Realization
open AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Query AbsoluteShtuka.Ranks.Hull ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem Matrix
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pair {U : (A.res p).M.Sub ι} {V : (A.res p).M.Sub κ}
    (hu : U ∈ Core A p ι) (hv : V ∈ Core A p κ) : U.directSum V ∈ Core A p (ι ⊕ κ) := by
  obtain ⟨q,rfl⟩ := hu
  obtain ⟨r,rfl⟩ := hv
  refine ⟨⟨q.vars ⊕ r.vars,q.eqs ⊕ r.eqs,q.space.directSum r.space,
    fromBlocks q.out 0 0 r.out,fromBlocks q.eqn 0 0 r.eqn⟩,?_⟩
  dsimp only [value]
  rw [A.red_directSum,MatrixDegreeCalculus.direct_sum_inf_ker_blocks, Sub.direct_sum_map_blocks]

theorem impose (t : Matrix κ ι (AlgebraicClosureZMod p)) {U : (A.res p).M.Sub ι}
    (hu : U ∈ Core A p ι) : U ⊓ Sub.comap t ⊥ ∈ Core A p ι := by
  obtain ⟨q,rfl⟩ := hu
  refine ⟨{q with eqn := fromRows q.eqn (t * q.out), eqs := q.eqs ⊕ κ, fe := inferInstance},?_⟩
  apply Sub.ext
  intro y
  dsimp only [value]
  simp only [Sub.sub_matrix_eq,Submodule.mem_inf,Sub.coe_map_subspace,Sub.comap_submodule_eq_comap,Sub.coe_bot,
    Submodule.mem_map,Submodule.mem_comap,Submodule.mem_bot,arithmetic_action_eq_elim,arithmetic_action_identity]
  constructor
  · rintro ⟨x,⟨hx,e⟩,rfl⟩
    exact ⟨⟨x,⟨hx,funext fun j => congrFun e (.inl j)⟩,rfl⟩,
      funext fun i => congrFun e (.inr i)⟩
  · rintro ⟨⟨x,⟨hx,e⟩,rfl⟩,f⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    rw [e,f]
    funext i
    cases i <;> rfl

theorem graph (t : Matrix κ ι (AlgebraicClosureZMod p)) {U : (A.res p).M.Sub ι} {V : (A.res p).M.Sub κ}
    (hu : U ∈ Core A p ι) (hv : V ∈ Core A p κ) :
    U ⊓ V.comap t ∈ Core A p ι := by
  classical
  let d := fromCols t (-(1 : Matrix κ κ (AlgebraicClosureZMod p)))
  let f := fromCols (1 : Matrix ι ι (AlgebraicClosureZMod p)) (0 : Matrix ι κ (AlgebraicClosureZMod p))
  have e : (U.directSum V ⊓ Sub.comap d ⊥).map f = U ⊓ V.comap t := by
    apply Sub.ext
    intro y
    rw [Sub.spec_iff_top]
    simp only [Sub.sub_matrix_eq,Submodule.mem_inf,Sub.direct_sum_submodules_iff_inl,Sub.submodule_system_iff_arithmetic_action,Sub.coe_bot,
      Submodule.mem_bot,d,f,arithmetic_action_from_cols,arithmetic_action_neg,arithmetic_action_eq_eval,arithmetic_action_eq_zero,add_zero,← sub_eq_add_neg,sub_eq_zero]
    constructor
    · rintro ⟨x,⟨⟨hx,hy⟩,eq⟩,rfl⟩
      exact ⟨hx,eq.symm ▸ hy⟩
    · rintro ⟨hy,hz⟩
      exact ⟨Sum.elim y (arithmeticAction _ t y),⟨⟨hy,hz⟩,rfl⟩,rfl⟩
  rw [← e]
  exact (coreMap f (⟨_,impose d (pair hu hv)⟩ : Core A p (ι ⊕ κ))).property

theorem stable : SubBotInfAppData (M := (A.res p).M.toSubmoduleSystem) (Core A p) := by
  classical
  constructor
  · intro i _
    exact ⟨label A p ⊥,(label_value _).trans (ArithmeticGaussianGeometry.red_eq_bot _)⟩
  · intro i _ U V hu hv
    simpa only [Sub.comap_one] using
      (graph (1 : Matrix i i (AlgebraicClosureZMod p)) hu hv)
  · rintro i _ _ _ ⟨q,rfl⟩ ⟨r,rfl⟩
    exact ⟨combine q r,value_combine _ _⟩
  · intro i j _ _ t U hu
    exact (coreMap t (⟨U,hu⟩ : Core A p i)).property
  · intro i j _ _ t V hv
    have hu : (⊤ : (A.res p).M.Sub i) ∈ Core A p i :=
      ⟨label A p ⊤,(label_value _).trans (ArithmeticGaussianGeometry.red_eq_top _)⟩
    simpa only [top_inf_eq] using graph t hu hv

theorem closed_laws (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    SubBotInfAppData (M := (A.res p).M.toSubmoduleSystem) (fun i _ => closure (Core A p i)) := by
  have e : (fun i (_ : Fintype i) => closure (Core A p i)) =
      (fun i (_ : Fintype i) => RealValuedLattice.rankClosure (L:=(A.res p).M.Sub i) (Core A p i)) := by
    funext i _
    exact Set.ext fun _ => Metric.mem_closure_iff
  rw [e]
  exact FiniteMassSubmoduleSystem.closed_under_generated (M := (A.res p).M) stable

#print axioms pair
#print axioms impose
#print axioms graph
#print axioms stable
#print axioms closed_laws
end AbsoluteShtuka.Realization
