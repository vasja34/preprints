module

public import UnaryHeights.Rebuilding.Split

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

def Small (X : b.SubU i) : Prop := ∃ S ∈ b.T.C i, b.sect S = X
variable {X Y : b.SubU i} {Z : b.SubU k}

theorem initial (i : Type) [Fintype i] : b.Small (⊥ : b.SubU i) :=
  ⟨_,b.T.bot_mem' _,b.zero _⟩

theorem small_image (t : Matrix k i ℤ) (x : b.Small X) : b.Small (X.map (b.op t)) := by
  obtain ⟨S,h,rfl⟩ := x
  exact ⟨_,b.T.map_mem_C _ _ h,b.image t h⟩

theorem small_pull (t : Matrix k i ℤ) (x : b.Small X) (z : b.Small Z) :
    b.Small (X ⊓ Z.comap (b.op t)) := by
  obtain ⟨S,h,rfl⟩ := x
  obtain ⟨R,g,rfl⟩ := z
  exact ⟨_,b.T.inf_comap_mem_C _ _ h _ g,by rw [b.meet,b.inverse]⟩

theorem small_join (x : b.Small X) (y : b.Small Y) : b.Small (X ⊔ Y) := by
  obtain ⟨S,h,rfl⟩ := x
  obtain ⟨R,g,rfl⟩ := y
  exact ⟨_,(b.T.C i).sup_mem h g,b.plus h g⟩

theorem small_meet (x : b.Small X) (y : b.Small Y) : b.Small (X ⊓ Y) := by
  obtain ⟨S,h,rfl⟩ := x
  obtain ⟨R,g,rfl⟩ := y
  exact ⟨_,(b.T.C i).inf_mem h g,b.meet _ _⟩

theorem divide (n : ℤ) (nz : n ≠ 0) (x : b.Small X) :
    ∃ R : b.SubU i, b.Small R ∧ ∀ v, v ∈ R ↔ n • v ∈ X := by
  classical
  obtain ⟨S,h,rfl⟩ := x
  let d : ℝ := padicValInt b.p.val n
  let R := b.T.scale (-d) S
  have r : R ∈ b.T.C i := b.T.scale_mem_C _ S h
  have eq : R.map (n • (1 : Matrix i i ℤ)) = S := by
    rw [b.typical R r n nz]
    change b.T.scale d (b.T.scale (-d) S) = S
    rw [← ClosedSubmoduleSystem.single_eq_mul _ _ h,add_neg_cancel,s_identity h]
  refine ⟨b.sect R,⟨_,r,rfl⟩,fun v => ?_⟩
  rw [← eq,b.image _ r,Submodule.mem_map]
  simp only [op,act_identity,arithmetic_action_eq_eval]
  exact ⟨fun m => ⟨v,m,rfl⟩,fun ⟨a,g,e⟩ => (b.cancel n nz e) ▸ g⟩

theorem product (x : b.Small X) (z : b.Small Z) : b.Small (ArithmeticProofFramework.directSum X Z) := by
  obtain ⟨S,h,rfl⟩ := x
  obtain ⟨R,g,rfl⟩ := z
  exact ⟨_,b.T.directSum_mem_C _ h _ g,rfl⟩

theorem covers (v : i → b.V) : ∃ S ∈ b.T.C i, v ∈ b.sect S := by
  classical
  choose D d h using fun j => (v j).property
  let d' : i → ↥(b.T.C Unit) := fun j => ⟨D j,d j⟩
  have : Nonempty ↥(b.T.C Unit) := ⟨⟨_,b.T.bot_mem' _⟩⟩
  obtain ⟨E,e⟩ := (Set.finite_range d').bddAbove
  refine ⟨_,ClosedSubmoduleSystem.comap_linear_map E.2,?_⟩
  change b.forget i v ∈ (E.val.pow i).val
  exact aeval_mem_submodule_fix_sub.mpr fun j => (show D j ≤ E.val from e (Set.mem_range_self j)) (h j)

end Base

end CoveredGeometry
