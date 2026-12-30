import SplitArithmetic.Charts
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! Once the second basis class lies in the mark, the remaining integer
is derived from the sheet. Level zero is allowed. -/
namespace SplitArithmetic
open Matrix
variable {ι : Type} [Fintype ι] {P : ArrayZ ι} {q : Label ι}

theorem combine_mark {a b : Plane} (h : mark P q a) (g : mark P q b) :
    mark P q (a+b) := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := g
  exact ⟨x+y, by rw [mulVec_add, hx, hy], map_add q x y⟩

theorem scale_mark {a : Plane} (h : mark P q a) (k : ℤ) :
    mark P q (k • a) := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨k • x, by rw [mulVec_smul, hx], map_zsmul q k x⟩

def vertical (P : ArrayZ ι) (q : Label ι) : AddSubgroup ℤ where
  carrier := {a | mark P q (0,a)}
  zero_mem' := ⟨0, mulVec_zero P, map_zero q⟩
  add_mem' := by
    intro a b g e
    change mark P q (0, a+b)
    simpa using combine_mark (show mark P q (0,a) from g) (show mark P q (0,b) from e)
  neg_mem' := by
    intro a h
    change mark P q (0,-a)
    simpa using scale_mark (show mark P q (0,a) from h) (-1)

theorem vertical_test (h : mark P q west) (x : Plane) :
    mark P q x ↔ x.2 ∈ vertical P q := by
  rcases x with ⟨a,b⟩
  change mark P q (a,b) ↔ mark P q (0,b)
  constructor
  · intro g
    simpa [west, Prod.smul_mk] using combine_mark g (scale_mark h a)
  · intro g
    simpa [west, Prod.smul_mk] using combine_mark g (scale_mark h (-a))

theorem integer_axis (S : AddSubgroup ℤ) : ∃ m : ℤ, 0 ≤ m ∧ ∀ y, y ∈ S ↔ m ∣ y := by
  obtain ⟨a, h⟩ := IsAddCyclic.exists_generator (α := S)
  refine ⟨|a.val|, abs_nonneg _, fun y => ?_⟩
  rw [abs_dvd, ← Int.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro g
    obtain ⟨k, e⟩ := AddSubgroup.mem_zmultiples_iff.mp (h ⟨y,g⟩)
    exact ⟨k, congrArg Subtype.val e⟩
  rintro ⟨k, rfl⟩
  exact S.zsmul_mem a.property k

theorem level_unique {m n : ℤ} (a : Frame P q m) (b : Frame P q n) : m = n := by
  refine Int.dvd_antisymm a.sign b.sign ?_ ?_
  · exact (a.stationary (0,n)).mp ((b.stationary _).mpr (dvd_refl n))
  · exact (b.stationary (0,m)).mp ((a.stationary _).mpr (dvd_refl m))

theorem origin (c : Chart P q) (h : mark P q west) : ∃! m : ℤ, Frame P q m := by
  obtain ⟨m, hm, g⟩ := integer_axis (vertical P q)
  have b : Frame P q m := ⟨c, hm, fun x => (vertical_test h x).trans (g x.2)⟩
  exact ⟨m, b, fun _ f => level_unique f b⟩

end SplitArithmetic
