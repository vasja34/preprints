module

public import UnaryHeights.Rebuilding.Linear

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

variable {X Y Z : b.SubU i} {S D : b.T.Sub i}

open Classical in
def read (X : b.SubU i) : b.T.Sub i :=
  if h : b.Small X then h.choose else ⊥

theorem read_small (X : b.SubU i) : b.read X ∈ b.T.C i := by
  unfold read
  split
  · exact (by assumption : b.Small X).choose_spec.1
  · exact b.T.bot_mem' _

theorem read_ok (h : b.Small X) : b.sect (b.read X) = X := by
  rw [read,dite_eq_left h]
  exact h.choose_spec.2

theorem uncut (s : S ∈ b.T.C i) : b.read (b.sect S) = S :=
  b.inj (b.read_small _) s (b.read_ok ⟨_,s,rfl⟩)

def part (D : b.T.Sub i) (X : b.SubU i) := b.read (b.sect D ⊓ X)
theorem part_small (D : b.T.Sub i) (X : b.SubU i) : b.part D X ∈ b.T.C i := b.read_small _

theorem eq (d : D ∈ b.T.C i) (x : b.Push X) :
    b.sect (b.part D X) = b.sect D ⊓ X := b.read_ok (b.clip ⟨_,d,rfl⟩ x)

theorem hit (d : D ∈ b.T.C i) (x : b.Push X) (h : b.sect D ≤ X) :
    b.part D X = D := b.inj (b.part_small _ _) d ((b.eq d x).trans (inf_eq_left.mpr h))

theorem part_le (d : D ∈ b.T.C i) (x : b.Push X) : b.part D X ≤ D :=
  (b.le (b.part_small _ _)).mp ((b.eq d x).trans_le inf_le_left)

theorem part_mono (d : D ∈ b.T.C i) (x : b.Push X) (y : b.Push Y) (h : X ≤ Y) :
    b.part D X ≤ b.part D Y := by
  rw [← b.le (b.part_small D X),b.eq d x,b.eq d y]
  exact inf_le_inf_left _ h

theorem part_inf (d : D ∈ b.T.C i) (x : b.Push X) (y : b.Push Y) :
    b.part D (X ⊓ Y) = b.part D X ⊓ b.part D Y := by
  apply b.inj (b.part_small _ _) ((b.T.C i).inf_mem (b.part_small _ _) (b.part_small _ _))
  rw [b.eq d (b.inter x y),b.meet,b.eq d x,b.eq d y,inf_inf_inf_comm,inf_idem]

theorem subpart (d : D ∈ b.T.C i) (s : S ∈ b.T.C i) (h : S ≤ D) (x : b.Push X) :
    b.part S X = b.part D X ⊓ S := by
  apply b.inj (b.part_small _ _) ((b.T.C i).inf_mem (b.part_small _ _) s)
  rw [b.eq s x,b.meet,b.eq d x,inf_comm _ (b.sect S),← inf_assoc,inf_eq_left.mpr ((b.le s).mpr h)]

theorem increasing (d : D ∈ b.T.C i) (s : S ∈ b.T.C i) (h : S ≤ D) (x : b.Push X) (y : b.Push Y) :
    b.T.rel (b.part S X) (b.part S Y) ≤ b.T.rel (b.part D X) (b.part D Y) := by
  rw [b.subpart d s h x,b.subpart d s h y]
  exact b.T.toMeasuredSubmoduleSystem.rel_bound_to_measured_submodule_system _ _ _

end Base

end CoveredGeometry
