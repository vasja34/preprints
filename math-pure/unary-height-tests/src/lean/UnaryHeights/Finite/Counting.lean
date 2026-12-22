module

public import Mathlib

@[expose] public section

/-! Counting analogue, with ordinary finite abelian groups. -/

noncomputable section
namespace HeightTest.Counting
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (X : AddSubgroup G) (Y : AddSubgroup H)

abbrev joined := X.map f ⊔ Y
abbrev fibre := X ⊓ Y.comap f

def sumMap : X × Y →+ joined f X Y where
  toFun u := ⟨f u.1.1 + u.2.1, AddSubgroup.mem_sup.mpr ⟨_,
    AddSubgroup.mem_map.mpr ⟨_, u.1.2, rfl⟩, _, u.2.2, rfl⟩⟩
  map_zero' := by ext; simp
  map_add' u v := by ext; simp; abel

theorem onto : Function.Surjective (sumMap f X Y) := by
  intro z
  obtain ⟨_,h,y,k,e⟩ := AddSubgroup.mem_sup.mp z.property
  obtain ⟨x,m,rfl⟩ := AddSubgroup.mem_map.mp h
  exact ⟨(⟨x,m⟩,⟨y,k⟩), Subtype.ext e⟩

theorem equation (u : X × Y) : u ∈ (sumMap f X Y).ker ↔ u.2.1 = -f u.1.1 := by
  rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
  change f u.1.1 + u.2.1 = 0 ↔ _
  rw [add_comm, eq_neg_iff_add_eq_zero]

def graph : (sumMap f X Y).ker ≃ fibre f X Y where
  toFun u := ⟨u.1.1.1, u.1.1.2, by
    apply AddSubgroup.mem_comap.mpr
    rw [← neg_mem_iff, ← (equation f X Y u.1).mp u.property]
    exact u.1.2.2⟩
  invFun x := ⟨(⟨x.1,x.2.1⟩, ⟨-f x.1, Y.neg_mem x.2.2⟩), (equation f X Y _).mpr rfl⟩
  left_inv u := Subtype.ext (Prod.ext rfl (Subtype.ext ((equation f X Y u.1).mp u.property).symm))
  right_inv _ := rfl

theorem product :
    Nat.card (joined f X Y) * Nat.card (fibre f X Y) = Nat.card X * Nat.card Y := by
  rw [mul_comm, ← Nat.card_congr (graph f X Y),
    AddSubgroup.card_ker_mul_card_of_surjective (onto f X Y), Nat.card_prod]

/-- Evaluate a two-entry row on an explicitly listed source and target. -/
def census {m : ℕ} [NeZero m] (a b : Fin m) (S : Finset (Fin m × Fin m)) (T : Finset (Fin m)) :
    ℕ × ℕ × ℕ × ℕ :=
  let row := fun u : Fin m × Fin m => a * u.1 + b * u.2
  let I := S.image row
  (I.card, (S.filter (fun u => row u = 0)).card,
    ((I ×ˢ T).image (fun v => v.1 + v.2)).card, (S.filter (fun u => row u ∈ T)).card)

def east : Finset (Fin 2 × Fin 2) := {(0,0), (1,0)}
def north : Finset (Fin 2 × Fin 2) := {(0,0), (0,1)}

theorem axes :
    census 1 0 east {0} = (2,1,2,1) ∧ census 1 0 north {0} = (1,2,1,2) ∧
    census 0 1 east {0} = (1,2,1,2) ∧ census 0 1 north {0} = (2,1,2,1) ∧
    census 1 1 east {0} = (2,1,2,1) ∧ census 1 1 north {0} = (2,1,2,1) ∧
    census 1 0 east {0,1} = (2,1,2,2) ∧ census 1 0 north {0,1} = (1,2,2,2) := by
  decide

end HeightTest.Counting
