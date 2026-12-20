module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.FromRowsFromCols
public import AbsoluteShtuka.Realization.Requirements
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SubCarrier
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SpecializationData

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.InfAssocFromRowsTheory ArithmeticProofFramework.ClosedSubmoduleSystem
open AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull

section Local
variable {A : ArithmeticGaussianGeometry} {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

/- Saturation is forced by dimensions. Derived directly from the map and
   pullback laws, using the local rank-nullity identity (ArithmeticFoundation.GaussianModels.StepRankIntegrals.SpecializationData). -/
theorem saturated {V : FiniteMassSubmoduleSystem.{0} ℚ} (b : SpecializationData V T) (t : Matrix κ ι ℤ) (S : V.Sub ι) :
    b.specialize (S.map (intMatrixCast ℚ t)) = T.pureHull ((b.specialize S).map t) := by
  have pure := (b.pure S).1
  have closed := T.map_mem_C t _ pure.1
  have size := local_rank_nullity pure t
  rw [← b.sub_eq_bot,← b.comap,(b.pure _).2,(b.pure _).2] at size
  refine ((inr_bound_bound closed (mono_identity_le t pure.2.1)).1.eq_of_le_of_local_rank_ge (b.pure _).1
    (pure_hull_le closed (b.pure _).1 (b.map t S)) ?_).symm
  rw [(b.pure _).2]
  linarith [rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S]

variable (A : ArithmeticGaussianGeometry) (b c : SpecializationData A.M T)
def SameCuts : Prop := ∀ x : Path, x.IsFinitelySupportedFiltration → ∀ a,
  b.specialize ((A.F x).step a) = c.specialize ((A.F x).step a)

theorem constructible (h : SameCuts A b c) {S : A.M.Sub ι}
    (made : A.toGaussianGeometry.IsStepGenerated S) : b.specialize S = c.specialize S := by
  induction made with
  | gen hx =>
    obtain ⟨x,a,ok,rfl⟩ := hx
    exact h x ok a
  | bot => rw [b.sub_eq_bot,c.sub_eq_bot]
  | inf _ _ e f => rw [b.comap_matrix_eq,c.comap_matrix_eq,e,f]
  | sup _ _ e f => rw [b.specialize_sup,c.specialize_sup,e,f]
  | @map _ _ _ _ t S _ e =>
    obtain ⟨z,u,hz,rfl⟩ := exists_integer_matrix_scale t
    rw [Sub.smul_mem_map_smul_eq hz,saturated,saturated,e]
  | @comap _ _ _ _ t S _ e =>
    obtain ⟨z,u,hz,rfl⟩ := exists_integer_matrix_scale t
    rw [Sub.comap_smul_of_is_unit hz, ← top_inf_eq (S.comap _), b.comap,c.comap,
        b.realize_top A.mass,c.realize_top A.mass,e]

theorem specialise_ext (h : SameCuts A b c) (S : A.M.Sub ι) :
    b.specialize S = c.specialize S := by
  let f (j : SpecializationData A.M T) (X : A.M.Sub ι) : SubCarrier T ι :=
    ⟨j.specialize X,(j.pure X).1⟩
  have contract (j : SpecializationData A.M T) := RealValuedLattice.rank_distance_map_le (f:=f j)
    (show Monotone (f j) from fun _ _ le => j.specialize.mono le) (fun X => (j.pure X).2)
  exact congrArg Subtype.val (RealValuedLattice.le_antisymm_le_of_forall_pos_le_add_eq (s := {X | A.toGaussianGeometry.IsStepGenerated X})
    (A.dense ι) (contract b) (contract c)
    (fun _ m => Subtype.ext (constructible A b c h m)) S)

theorem specialise_unique (h : SameCuts A b c) : b = c := by
  have eq : @b.specialize = @c.specialize := by
    funext i inst
    exact OrderHom.ext _ _ (funext fun X => specialise_ext A b c h X)
  cases b
  cases c
  cases eq
  rfl
end Local

/- A closed target containing only reductions of rational finite terms already
   contains the whole special fibre. No shift/rotation closure is imposed. -/
theorem finite_inputs (p : Nat.Primes) (V : ∀ i [Fintype i], Set (Bundle p i))
    (ops : SubBotInfAppData (M:=(omegaPrime.res p).M.toSubmoduleSystem) V)
    (closed : ∀ i [Fintype i], RealValuedLattice.rankClosure (L:=Bundle p i) (V i) ⊆ V i)
    (basic : ∀ i [Fintype i] (S : omegaPrime.M.Sub i), omegaPrime.toGaussianGeometry.IsStepGenerated S →
      omegaPrime.red p S ∈ V i) :
    ∀ i [Fintype i], V i = Set.univ := by
  have red {i} [Fintype i] (S : omegaPrime.M.Sub i) : omegaPrime.red p S ∈ V i := by
    apply closed i
    intro ε he
    obtain ⟨U,hU,t⟩ := omegaPrime.dense i S ε he
    exact ⟨_,basic i U hU,lt_of_le_of_lt
      (RealValuedLattice.rank_distance_map_le (L:=omegaPrime.M.Sub i) (L':=Bundle p i)
        (omegaPrime.red p).monotone (omegaPrime.rank_red p) S U) t⟩
  intro i _
  refine Set.eq_univ_of_forall fun X => closed i ?_
  intro ε he
  obtain ⟨Y,hY,d⟩ := generated p i X ε he
  obtain ⟨q,rfl⟩ := AbsoluteShtuka.Construction.eliminate (A:=omegaPrime) (p:=p)
    (fun x a => (all_cuts p x a).symm) hY
  exact ⟨_,ops.map q.out (ops.inf (red q.space) (ops.comap q.eqn (ops.bot q.eqs))),d⟩

#print axioms saturated
#print axioms constructible
#print axioms specialise_unique
#print axioms finite_inputs
end AbsoluteShtuka.Realization
