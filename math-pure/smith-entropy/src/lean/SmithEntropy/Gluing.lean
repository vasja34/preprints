module

public import SmithEntropy.Pivot

@[expose] public section
noncomputable section

/-! Two surjections describe complementary subspaces in bases of the projection lattices. No choice of a splitting in the smaller lattice is made. -/

namespace SmithEntropy

open AddSubgroup Function
variable {I J G : Type} [AddCommGroup G]
variable {R : Type} {n : ℕ}
open scoped Classical

abbrev Ambient (I J : Type) := (I → ℤ) × (J → ℤ)
abbrev ArraySpace (I J R : Type) := (I → R → ℤ) × (J → R → ℤ)

structure Gluing (I J G : Type) [AddCommGroup G] where
  left : (I → ℤ) →+ G
  right : (J → ℤ) →+ G
  ontoL : Surjective left
  ontoR : Surjective right

namespace Gluing
variable (g : Gluing I J G)

def difference : Ambient I J →+ G where
  toFun x := g.left x.1 - g.right x.2
  map_zero' := by simp
  map_add' _ _ := by simp; abel

def lattice := g.difference.ker

theorem aligned {x : Ambient I J} :
    x ∈ g.lattice ↔ g.left x.1 = g.right x.2 := sub_eq_zero

theorem onto : Surjective g.difference := by
  intro b
  obtain ⟨x,hx⟩ := g.ontoL b
  exact ⟨(x,0), by simp [difference, hx]⟩

theorem index : g.lattice.index = Nat.card G := by
  rw [lattice,index_ker, AddMonoidHom.range_eq_top.mpr g.onto,card_top]

def common : g.lattice →+ G where
  toFun x := g.left x.val.1
  map_zero' := map_zero _
  map_add' x y := map_add _ x.val.1 y.val.1

theorem common_onto : Surjective g.common := by
  intro b
  obtain ⟨x,hx⟩ := g.ontoL b
  obtain ⟨y,hy⟩ := g.ontoR b
  exact ⟨⟨(x,y),g.aligned.mpr (hx.trans hy.symm)⟩, hx⟩

theorem two_axes (x : g.lattice) :
    x ∈ g.common.ker ↔ (x.val.1,0) ∈ g.lattice ∧ (0,x.val.2) ∈ g.lattice := by
  have h := g.aligned.mp x.property
  simp [aligned,common,← h,eq_comm]

def defect : (g.lattice ⧸ g.common.ker) ≃+ G :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ g.common_onto

theorem defect_size : g.common.ker.index = Nat.card G := Nat.card_congr g.defect.toEquiv

def readRow (a : ArraySpace I J R) (j : R) : Ambient I J :=
  (fun s => a.1 s j, fun t => a.2 t j)

def rows (R : Type) : ArraySpace I J R →+ (R → G) where
  toFun a j := g.difference (readRow a j)
  map_zero' := by ext1 j; exact map_zero _
  map_add' a b := by ext1 j; exact map_add g.difference (readRow a j) (readRow b j)

def integral (R : Type) := (g.rows R).ker

theorem integral_iff (a : ArraySpace I J R) :
    a ∈ g.integral R ↔ ∀ j, readRow a j ∈ g.lattice :=
  Iff.intro (fun h j => congrFun (AddMonoidHom.mem_ker.mp h) j)
    (fun h => funext fun j => AddMonoidHom.mem_ker.mp (h j))

theorem onto_rows (R : Type) : Surjective (g.rows R) := by
  intro f
  choose x h using fun j => g.onto (f j)
  exact ⟨(fun i j => (x j).1 i, fun i j => (x j).2 i),funext h⟩

theorem global_index (R : Type) [Fintype R] :
    (g.integral R).index = Nat.card G ^ Fintype.card R := by
  rw [integral,index_ker,AddMonoidHom.range_eq_top.mpr (g.onto_rows R),card_top,Nat.card_fun,
    Nat.card_eq_fintype_card (α := R)]

end Gluing
end SmithEntropy
