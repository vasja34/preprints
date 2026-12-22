module

public import UnaryHeights.Rebuilding.Complete

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

open Classical in
def mark (S : b.T.Sub i) : b.linear.Sub i :=
  if h : S ∈ b.T.C i then b.pack (b.sect S) (b.pure ⟨_,h,rfl⟩) else ⊥

theorem mark_eq {S : b.T.Sub i} (s : S ∈ b.T.C i) : (b.mark S).val = b.sect S := by
  rw [mark,dite_eq_left s]; rfl

def frame : Frame b.T b.space where
  j := b.mark
  zero := by
    intro i _
    apply Subtype.ext
    rw [b.mark_eq (b.T.bot_mem' _),b.zero]; rfl
  add := by
    intro i _ X Y x y
    apply Subtype.ext
    change (b.mark (X ⊔ Y)).val = (b.mark X).val ⊔ (b.mark Y).val
    rw [b.mark_eq ((b.T.C i).sup_mem x y),b.plus x y,b.mark_eq x,b.mark_eq y]
    rfl
  image := by
    intro i k _ _ t X x
    apply Subtype.ext
    change (b.mark (X.map t)).val = (b.mark X).val.map (b.op t)
    rw [b.mark_eq (b.T.map_mem_C _ _ x),b.image t x,b.mark_eq x]
  pull := by
    intro i k _ _ t X Y x y
    apply Subtype.ext
    change (b.mark (X ⊓ Y.comap t)).val = (b.mark X).val ⊓ (b.mark Y).val.comap (b.op t)
    rw [b.mark_eq (b.T.inf_comap_mem_C t _ x _ y),b.meet,b.inverse,b.mark_eq x,b.mark_eq y]
    rfl
  rel := by
    intro i _ X Y x y
    change b.cost (b.mark X).val (b.mark Y).val = _
    rw [b.mark_eq x,b.mark_eq y,b.old_cost x y]

abbrev model := b.frame.model

theorem val {S : b.T.Sub i} (s : S ∈ b.T.C i) : (b.frame.j S).val = b.sect S := b.mark_eq s

theorem one_step (X : b.model.Sub i) :
    ∃ (k : Type) (_ : Fintype k) (a : Matrix k i ℤ) (S : b.T.Sub k),
      S ∈ b.T.C k ∧ (b.frame.j S).comap a = X := by
  obtain ⟨m,u,a,_,⟨S,s,rfl⟩,e⟩ := b.normal (b.form X)
  refine ⟨m,u,a,S,s,Subtype.ext ?_⟩
  change (b.frame.j S).val.comap (b.op a) = _
  rwa [b.val s]

theorem cover_all (v : i → b.model.W) : ∃ X ∈ b.model.C i, v ∈ X.val := by
  obtain ⟨D,d,h⟩ := b.covers v
  exact ⟨_,b.frame.mem_c d,(b.val d).symm ▸ h⟩

theorem covered : Covered b.model := b.cover_all
theorem seen : Seen b.model := from_cover b.covered

theorem minimal (D : MarkedSystem.Domain.Family b.model) (i : Type) [Fintype i] :
    D.parts i = Set.univ := by
  apply Set.eq_univ_of_forall
  intro X
  obtain ⟨m,_,t,S,s,rfl⟩ := b.one_step X
  exact D.linear.comap t (D.contains _ (b.frame.mem_c s))

end Base

end CoveredGeometry
