module

public import UnaryHeights.Rebuilding.Gauge

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

variable {X Y : b.SubU i} {R Z : b.SubU k}

theorem cover_image (t : Matrix k i ℤ) (x : b.Push X) (r : b.Small R)
    (h : R ≤ X.map (b.op t)) :
    ∃ S, b.Small S ∧ S ≤ X ∧ R ≤ S.map (b.op t) := by
  obtain ⟨m,_,a,P,p,rfl⟩ := x
  have q := b.small_join r (b.small_image t p)
  obtain ⟨B,d,f⟩ := b.liftable (t * a) (b.slice_range (t * a) q) inf_le_left
  refine ⟨_,b.small_join p (b.small_image a d),sup_le_sup le_rfl
    (fun _ h => by obtain ⟨u,_,rfl⟩ := h; exact ⟨u,rfl⟩),?_⟩
  have c : (B.map (b.op a)).map (b.op t) = B.map (b.op (t * a)) := by
    simp only [op,arithmetic_action_identity_measured_systems,Submodule.map_comp]
  rw [Submodule.map_sup,c,f]
  rw [Submodule.map_sup] at h
  intro v hv
  obtain ⟨z,mz,w,⟨y,⟨u,rfl⟩,rfl⟩,e⟩ := Submodule.mem_sup.mp (h hv)
  refine Submodule.mem_sup.mpr ⟨_,mz,_,⟨⟨u,arithmetic_action_identity t a u⟩,?_⟩,e⟩
  rw [show b.op t (b.op a u) = v - z from eq_sub_iff_add_eq'.mpr e]
  exact (R ⊔ P.map (b.op t)).sub_mem (Submodule.mem_sup_left hv) (Submodule.mem_sup_right mz)

theorem exact_image (t : Matrix k i ℤ) (x : b.Push X) (r : b.Small R)
    (h : R ≤ X.map (b.op t)) :
    ∃ S, b.Small S ∧ S ≤ X ∧ S.map (b.op t) = R := by
  obtain ⟨P,p,l,g⟩ := b.cover_image t x r h
  refine ⟨_,b.small_pull t p r,inf_le_left.trans l,le_antisymm
    (Submodule.map_le_iff_le_comap.mpr inf_le_right) ?_⟩
  intro v m
  obtain ⟨u,z,rfl⟩ := g m
  exact ⟨u,⟨z,m⟩,rfl⟩

theorem image_test (t : Matrix k i ℤ) {S : b.T.Sub i} {D : b.T.Sub k}
    (s : S ∈ b.T.C i) (d : D ∈ b.T.C k) :
    b.T.rel S (b.part S ((b.sect D).comap (b.op t))) = b.T.rel (S.map t) D := by
  rw [part,← b.inverse,← b.meet,b.uncut (b.T.inf_comap_mem_C t _ s _ d),
    b.T.rel_inf,b.T.toMeasuredSubmoduleSystem.rel_map_comap]

theorem test_cost (t : Matrix k i ℤ) (x : b.Push X) {D : b.T.Sub k} (d : D ∈ b.T.C k) :
    b.cost (X.map (b.op t)) (b.sect D) = b.cost X ((b.sect D).comap (b.op t)) := by
  have y := b.pure (X:=b.sect D) ⟨_,d,rfl⟩
  have u := b.forward t x
  have v := b.backward t y
  apply le_antisymm
  · apply b.bound u y
    intro R r e
    obtain ⟨_,⟨S,s,rfl⟩,l,f⟩ := b.exact_image t x ⟨_,r,rfl⟩ e
    rw [← b.image t s] at f
    have h := b.probe x v s l
    rw [b.bounded_target r d,← b.inj (b.T.map_mem_C t _ s) r f,← b.image_test t s d]
    exact h
  · apply b.bound x v
    intro S s e
    have h := b.T.map_mem_C t S s
    rw [b.image_test t s d,← b.bounded_target h d]
    apply b.probe u y h
    rw [b.image t s]
    exact Submodule.map_mono e

end Base

end CoveredGeometry
