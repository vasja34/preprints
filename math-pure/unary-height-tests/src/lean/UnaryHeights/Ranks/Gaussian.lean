module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.GaussianGeometry
public import UnaryHeights.Ranks.Twin

@[expose] public section

/-! The doubled reduction is still an object over the same field. -/
noncomputable section
namespace RankConstruction
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RadialMetricAction
variable {K : Type} [Field K] (B : GaussianGeometry K)

def dupF (x : PartitionPath MixedAlphabetIndex) : (twin B.M).F :=
  mapFiltration (incl B.M) (incl_dim B.M Unit) (B.F x)

theorem dup_step (x : PartitionPath MixedAlphabetIndex) (a : ℝ) :
    (dupF B x).step a = (incl B.M).app Unit ((B.F x).step a) := rfl

theorem dup_meet (x y : PartitionPath MixedAlphabetIndex) (a b : ℝ) :
    FiniteMassSubmoduleSystem.rank (M := twin B.M) ((dupF B x).step a ⊓ (dupF B y).step b) =
    FiniteMassSubmoduleSystem.rank (M := B.M) ((B.F x).step a ⊓ (B.F y).step b) := by
  rw [dup_step, dup_step, ← Hom.app_identity, incl_dim B.M Unit]

theorem dup_sum {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → PartitionPath MixedAlphabetIndex) (a : κ → ℝ) :
    FiniteMassSubmoduleSystem.rank (M := twin B.M) (⨆ i, Sub.columnImage (fun r => v r i) ((dupF B (x i)).step (a i))) =
    FiniteMassSubmoduleSystem.rank (M := B.M) (⨆ i, Sub.columnImage (fun r => v r i) ((B.F (x i)).step (a i))) := by
  rw [← incl_dim B.M ρ (⨆ i, Sub.columnImage (fun r => v r i) ((B.F (x i)).step (a i)))]
  simp only [← Finset.sup_univ_eq_iSup, Hom.app_eq_sup, Hom.app_column_image, dup_step]

def duplicate : GaussianGeometry K where
  M := twin B.M
  mass := by
    change FiniteMassSubmoduleSystem.rank (M := twin B.M) (⊤ : (twin B.M).Sub Unit) = 1
    rw [← (incl B.M).app_eq_top, incl_dim B.M Unit]
    exact B.mass
  F := dupF B
  act := diagonalAction B.M B.act
  rank_act := action_dim B.M B.act B.rank_act
  act_step_eq_step_move g x a h := by rw [dup_step, action_incl, B.act_step_eq_step_move g x a h, dup_step]
  chain := by
    intro I x y hx hy h p q r hp hq hr a b
    exact (dup_meet B x y a b).trans (B.chain I x y hx hy h p q r hp hq hr a b)
  normal := by
    intro x y hx hy
    obtain ⟨p,q,r,h⟩ := B.normal x y hx hy
    exact ⟨p,q,r,fun a b => (dup_meet B x y a b).trans (h a b)⟩
  scale t x ht hx := by
    unfold dupF
    rw [B.scale t x ht hx, FiniteMassSubmoduleSystem.map_filtration_smul]
  add I J x y hx hy h := by
    unfold dupF
    rw [B.add I J x y hx hy h, FiniteMassSubmoduleSystem.cone_identity]
  lift t I x hx := by
    unfold dupF
    rw [B.lift t I x hx, FiniteMassSubmoduleSystem.cone_identity, FiniteMassSubmoduleSystem.map_filtration_smul]
  dist_lift t I x y hx hy := by
    unfold dupF
    rw [(isometry_cone _ _).dist_eq, (isometry_cone _ _).dist_eq, B.dist_lift t I x y hx hy]
  power := by
    intro m c ρ κ _ _ v x a hx
    refine (dup_sum B v (fun i => c.pow (x i)) a).trans ?_
    exact (B.power c v x a hx).trans
      (dup_sum B v (fun i => PartitionPath.listSum (List.ofFn (x i))) a).symm

end RankConstruction
