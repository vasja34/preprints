import Splitting.Coordinates

namespace Splitting
open Term

theorem separate_neighbours (x : Term) : ¬ x ◇ a ≃ₛ x ◇ b := by
  intro h
  exact distinct_letters.1 (cancel ((Eqv.swap _ _).trans (h.trans (.swap _ _))))

theorem translated_edges (x y z : Term) :
    Tells (PairOf (x ◇ z) (y ◇ z)) ↔ Tells (PairOf x y) := by
  rw [edge_chart,edge_chart,weight,weight]
  omega

theorem move_vertex (x y : Term) :
    ∃ z, x ◇ z ≃ₛ y ∧ (∀ v, v ◇ z ◇ mirror z ≃ₛ v) ∧
      (∀ v, v ◇ mirror z ◇ z ≃ₛ v) ∧
      ∀ u v, Tells (PairOf (u ◇ z) (v ◇ z)) ↔ Tells (PairOf u v) :=
  ⟨y ◇ mirror x, difference _ _, fun _ => undo_common _ _, fun _ => place _ _,
    fun _ _ => translated_edges _ _ _⟩

theorem reflected_edges (x y : Term) :
    Tells (PairOf (mirror x) (mirror y)) ↔ Tells (PairOf x y) := by
  rw [edge_chart,edge_chart,reflected,reflected]
  omega

universe u
def lookup {R : Type u} (q : Term → R) (n : Int) := q (showForm (readInt n))

theorem back_to_row {R : Type u} {q : Term → R} (hq : Respects q) (x : Term) :
    lookup q (weight x) = q x :=
  hq _ _ ((weight_iff _ _).mpr (weight_onto _))

theorem centres {R : Type u} {q : Term → R} (hq : Respects q) (v : Term) :
    Like q v ↔ ∀ n, lookup q (weight v + n) = lookup q (weight v - n) := by
  have fix (x : Term) :
      q (x ◇ v) = lookup q (weight v + weight x) ∧
      q (mirror x ◇ v) = lookup q (weight v - weight x) := by
    rw [← back_to_row hq (x ◇ v), ← back_to_row hq (mirror x ◇ v),weight,weight,reflected,
        Int.add_comm (weight x),Int.add_comm (-weight x),Int.sub_eq_add_neg]
    exact ⟨rfl,rfl⟩
  rw [reflection]
  constructor
  · intro h n
    let x := showForm (readInt n)
    have eq := ((fix x).1.symm.trans (h x)).trans (fix x).2
    simpa only [x,weight_onto] using eq
  · intro h x
    exact ((fix x).1.trans (h _)).trans (fix x).2.symm

theorem centre_period {R : Type u} {q : Term → R} (hq : Respects q)
    {x y : Term} (a : Like q x) (b : Like q y) (i : Int) :
    lookup q (i + 2 * (weight y - weight x)) = lookup q i := by
  have reflect_at (z : Term) (h : Like q z) (n : Int) :
      lookup q (2 * weight z - n) = lookup q n := by
    have hh := (centres hq z).mp h (weight z - n)
    rwa [show weight z + (weight z - n) = 2 * weight z - n by omega,
      show weight z - (weight z - n) = n by omega] at hh
  rw [show i + 2 * (weight y - weight x) = 2 * weight y - (2 * weight x - i) by omega,
      reflect_at y b, reflect_at x a]

end Splitting
