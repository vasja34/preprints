module

public import UnaryHeights.Construction.Reconstruction

@[expose] public section

noncomputable section
namespace GaussianModel
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RealValuedLattice RankConstruction

attribute [local instance] RealValuedLattice.metricSpaceInProof

section MetricOrder
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι]
theorem dist_zero (U : M.Sub ι) : dist (⊥ : M.Sub ι) U = FiniteMassSubmoduleSystem.rank (M := M) U := by
  change rankDistance (L := M.Sub ι) ⊥ U = _
  rw [RealValuedLattice.rank_distance_of_le bot_le, sub_card_eq, sub_card_eq, FiniteMassSubmoduleSystem.rank_bot, sub_zero]

theorem order_test (U V : M.Sub ι) :
    U ≤ V ↔ dist U V = FiniteMassSubmoduleSystem.rank (M := M) V - FiniteMassSubmoduleSystem.rank (M := M) U := by
  constructor
  · exact fun h => RealValuedLattice.rank_distance_of_le (L := M.Sub ι) h
  · intro h
    change FiniteMassSubmoduleSystem.rank (M := M) (U ⊔ V) - FiniteMassSubmoduleSystem.rank (M := M) (U ⊓ V) = _ at h
    apply sup_eq_right.mp
    exact (eq_of_le_of_rank_ge (M := M) le_sup_right (by linarith [rank_sup_add_rank_inf (M := M) U V])).symm

theorem preserve_dim {f : M.Sub ι → N.Sub ι} (hi : Isometry f) (hz : f ⊥ = ⊥)
    (U : M.Sub ι) : FiniteMassSubmoduleSystem.rank (M := N) (f U) = FiniteMassSubmoduleSystem.rank (M := M) U := by
  rw [← dist_zero, ← hz, hi.dist_eq, dist_zero]

theorem preserve_order {f : M.Sub ι → N.Sub ι} (hi : Isometry f) (hz : f ⊥ = ⊥)
    (U V : M.Sub ι) : f U ≤ f V ↔ U ≤ V := by
  rw [order_test, order_test, hi.dist_eq, preserve_dim hi hz, preserve_dim hi hz]
end MetricOrder

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem phi_zero : phi p ι ⊥ = ⊥ := by
  rw [← omega.red_eq_bot p, phi_red]

theorem phi_dim (U : Spaces p ι) : FiniteMassSubmoduleSystem.rank (M := (omega.res p).M) (phi p ι U) =
    FiniteMassSubmoduleSystem.rank (M := (omega.res p).M) U := preserve_dim (isometric p ι) phi_zero U

theorem phi_order (U V : Spaces p ι) : phi p ι U ≤ phi p ι V ↔ U ≤ V :=
  preserve_order (isometric p ι) phi_zero U V

def latticeFrob (p : Nat.Primes) (ι : Type) [Fintype ι] : Spaces p ι ≃o Spaces p ι :=
  ⟨Equiv.ofBijective _ (bijective p ι), phi_order _ _⟩

theorem phi_pre (t : Matrix κ ι (AlgebraicClosureZMod p)) (V : Spaces p κ) :
    phi p ι (V.comap t) = (phi p κ V).comap (t.map fun x => x ^ p.val) := by
  apply eq_of_forall_le_iff
  intro X
  obtain ⟨U,rfl⟩ := (bijective p ι).2 X
  rw [phi_order, ← Sub.comap_submodule_iff, ← Sub.comap_submodule_iff, ← phi_map, phi_order]

theorem phi_move (g : renamingGroup MixedAlphabetIndex) (U : Spaces p ι) :
    phi p ι (((omega.res p).act.hom g).app ι U) =
      ((omega.res p).act.hom g).app ι (phi p ι U) := by
  let f := (omega.res p).act.hom g
  have hf : SubAppCondition (M := (omega.res p).M) (N := (omega.res p).M) f :=
    (omega.res p).rank_act g
  have ci : Isometry (f.app ι) := Isometry.of_dist_eq hf.rank_distance_app
  refine (query_dense p ι).induction_on U (p := fun V =>
    phi p ι (f.app ι V) = f.app ι (phi p ι V))
    (isClosed_eq ((isometric p ι).continuous.comp ci.continuous)
      (ci.continuous.comp (isometric p ι).continuous)) ?_
  intro q
  let r : Query omega p ι := {q with space := (omega.act.hom g).app _ q.space}
  have h (k : Query omega p ι) :
      f.app ι k.value = ({k with space := (omega.act.hom g).app _ k.space} : Query omega p ι).value := by
    simp only [f, Query.value, Hom.app_map, Hom.app_identity, Hom.app_comap, Hom.app_eq_bot, omega.red_act]
  rw [h,phi_query,phi_query,h]
  rfl

theorem phi_step (x : PartitionPath MixedAlphabetIndex) (a : ℝ) :
    phi p Unit (((omega.res p).F x).step a) = ((omega.res p).F x).step a := by
  rw [← all_steps,phi_red]

end GaussianModel
