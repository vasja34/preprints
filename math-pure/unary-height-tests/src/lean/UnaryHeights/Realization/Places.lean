module

public import UnaryHeights.Realization.Initial
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SubCarrier
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.AppEqRel
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SpecializationData

@[expose] public section

noncomputable section
namespace IntegralRealization
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.InfAssocFromRowsTheory ArithmeticProofFramework.RealValuedLattice

variable {ι κ : Type} [Fintype ι] [Fintype κ] {T : ClosedSubmoduleSystem} {M : FiniteMassSubmoduleSystem.{0} ℚ}

-- Purity and the dimension of the kernel identify this saturation.
theorem saturated (b : SpecializationData M T) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.specialize (S.map (intMatrixCast ℚ t)) = T.pureHull ((b.specialize S).map t) := by
  have h := (b.pure S).1
  have c := T.map_mem_C t _ h.1
  have e := local_rank_nullity h t
  rw [← b.sub_eq_bot, ← b.comap, (b.pure _).2, (b.pure _).2] at e
  symm
  refine (inr_bound_bound c (mono_identity_le t h.2.1)).1.eq_of_le_of_local_rank_ge (b.pure _).1
    (pure_hull_le c (b.pure _).1 (b.map t S)) ?_
  rw [(b.pure _).2]
  exact le_of_eq (add_right_cancel ((FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker _ S).symm.trans e))

variable (A : ArithmeticGaussianGeometry) (b c : SpecializationData A.M T)
def AgreeOnCuts : Prop := ∀ U ∈ A.toGaussianGeometry.stepSubspaces, b.specialize U = c.specialize U

theorem finite_sp (h : AgreeOnCuts A b c) (S : A.M.Sub ι) (hs : A.toGaussianGeometry.IsStepGenerated S) :
    b.specialize S = c.specialize S := by
  induction hs with
  | gen u => exact h _ u
  | bot => rw [b.sub_eq_bot,c.sub_eq_bot]
  | inf _ _ e f => rw [b.comap_matrix_eq,c.comap_matrix_eq,e,f]
  | sup _ _ e f => rw [b.specialize_sup,c.specialize_sup,e,f]
  | @map _ _ _ _ t X _ e =>
    obtain ⟨k,u,hu,rfl⟩ := exists_integer_matrix_scale t
    rw [smul_mem_map_smul_eq hu,saturated,saturated,e]
  | @comap _ _ _ _ t X _ e =>
    obtain ⟨k,u,hu,rfl⟩ := exists_integer_matrix_scale t
    rw [comap_smul_of_is_unit hu,← top_inf_eq (X.comap _),b.comap,c.comap,b.realize_top A.mass,c.realize_top A.mass,e]

theorem sp_unique (h : AgreeOnCuts A b c) (S : A.M.Sub ι) :
    b.specialize S = c.specialize S := by
  let lift (d : SpecializationData A.M T) (X : A.M.Sub ι) : SubCarrier T ι :=
    ⟨d.specialize X,(d.pure X).1⟩
  have mono (d : SpecializationData A.M T) : Monotone (lift d) := fun _ _ e => d.specialize.mono e
  exact congrArg Subtype.val (le_antisymm_le_of_forall_pos_le_add_eq (s := {X : A.M.Sub ι | A.toGaussianGeometry.IsStepGenerated X})
    (f := lift b) (g := lift c) (A.dense ι)
    (rank_distance_map_le (mono b) fun X => (b.pure X).2)
    (rank_distance_map_le (mono c) fun X => (c.pure X).2)
    (fun X hx => Subtype.ext (finite_sp A b c h X hx)) S)

def LiftLaw (p : Nat.Primes) (f : A.M.F → (A.pl p).T.toLatticeSystem.X) : Prop :=
  Continuous f ∧ ∀ y : A.M.F, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => (A.pl p).T.scale (-β) (A.realize p (y.step β))) (f y).pt.1

theorem lift_unique (p : Nat.Primes) : ∃! f, LiftLaw A p f := by
  have h : LiftLaw A p (A.pl p).realizeFiltration := by
    refine ⟨(A.pl p).continuous_realizeFiltration, fun y hy => ?_⟩
    simp only [A.realize_eq_pl]
    exact (A.pl p).isLUB_realizeFiltration y hy
  refine ⟨_,h,fun g k => Continuous.ext_on L2Filtration.dense_finite_range k.1 h.1 ?_⟩
  intro y hy
  exact L2Point.ext (Subtype.ext ((k.2 y hy).unique (h.2 y hy)))

end IntegralRealization
