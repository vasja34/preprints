module

public import UnaryHeights.Rebuilding.Slices

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

def Push (X : b.SubU i) : Prop :=
  ∃ (k : Type) (_ : Fintype k) (a : Matrix i k ℤ) (S : b.SubU i),
    b.Small S ∧ S ⊔ (b.op a).range = X

def Pull (X : b.SubU i) : Prop :=
  ∃ (k : Type) (_ : Fintype k) (t : Matrix k i ℤ) (R : b.SubU k),
    b.Small R ∧ R.comap (b.op t) = X

variable {X : b.SubU i} {Y : b.SubU k}

theorem slice_range (a : Matrix k i ℤ) (s : b.Small Y) :
    b.Small ((b.op a).range ⊓ Y) := by
  obtain ⟨t,e⟩ := b.free_range a
  rw [e,inf_comm,LinearMap.ker]
  exact b.small_pull t s (b.initial _)

theorem liftable (a : Matrix k i ℤ) (s : b.Small Y) (h : Y ≤ (b.op a).range) :
    ∃ P, b.Small P ∧ P.map (b.op a) = Y := by
  obtain ⟨t,n,nz,e⟩ := b.den a
  obtain ⟨P,g,eq⟩ := b.divide n nz (b.small_image t s)
  refine ⟨P,g,?_⟩
  have inv (y) (m : y ∈ Y) : b.op a (b.op t y) = n • y := by
    obtain ⟨x,rfl⟩ := h m
    exact e x
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,m,ez⟩ := (eq x).mp hx
    have zxy : z = b.op a x := b.cancel n nz (by rw [← inv z m,ez,map_zsmul])
    exact zxy ▸ m
  · intro m
    obtain ⟨x,hx⟩ := (b.scalar n nz).2 (b.op t y)
    change n • x = b.op t y at hx
    refine ⟨x,(eq x).mpr ⟨y,m,hx.symm⟩,b.cancel n nz ?_⟩
    rw [← map_zsmul,hx,inv y m]

theorem normal (x : b.Push X) : b.Pull X := by
  obtain ⟨k,_,a,S,s,rfl⟩ := x
  obtain ⟨t,e⟩ := b.free_range a
  exact ⟨_,_,t,_,b.small_image t s,by rw [Submodule.comap_map_eq,e]⟩

theorem solve (x : b.Pull X) : b.Push X := by
  obtain ⟨k,_,a,R,r,rfl⟩ := x
  obtain ⟨t,e⟩ := b.free_kernel a
  obtain ⟨S,s,h⟩ := b.liftable a (b.slice_range a r) inf_le_left
  have key : S.map (b.op a) = (R.comap (b.op a)).map (b.op a) := h.trans (Submodule.map_comap_eq _ _).symm
  refine ⟨i,inferInstance,t,S,s,?_⟩
  rw [← e,← Submodule.comap_map_eq,key]
  exact le_antisymm (Submodule.comap_mono (Submodule.map_comap_le _ _)) (Submodule.le_comap_map _ _)

theorem pure (s : b.Small X) : b.Push X := by
  classical
  exact b.solve ⟨_,_,(1 : Matrix i i ℤ),X,s,by simp [op]⟩

theorem clip (s : b.Small X) {Z : b.SubU i} (q : b.Push Z) : b.Small (X ⊓ Z) := by
  obtain ⟨k,_,t,R,r,rfl⟩ := b.normal q
  exact b.small_pull t s r

end Base

end CoveredGeometry
