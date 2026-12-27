module

public import History.Planes

@[expose] public section

/-! Small exact linear algebra for two nested auxiliary comparisons.
Two copies of a plane form one block. The reference is their diagonal. -/
namespace History
noncomputable section
open Module

inductive LineCode where
  | box (i j : Bool)
  | oblique
  deriving DecidableEq

open LineCode

def subPlane : LineCode → Plane
  | box i j => maskPlane i j
  | oblique => slant

def lineCount : LineCode → ℕ
  | box i j => i.toNat + j.toNat
  | oblique => 1

def lineMeet : LineCode → LineCode → LineCode
  | box i j, box u v => box (i && u) (j && v)
  | oblique, oblique => oblique
  | box i j, oblique | oblique, box i j => if i && j then oblique else box false false

theorem sub_rank (a : LineCode) : finrank Scalar (subPlane a) = lineCount a := by
  cases a with
  | oblique => exact slant_rank
  | box i j =>
    have h := mask_dim i j
    unfold planeDim at h
    cases i <;> cases j <;> norm_num [subPlane,lineCount,Bool.toNat] at h ⊢ <;> exact_mod_cast h

theorem sub_meet (a b : LineCode) :
    subPlane a ⊓ subPlane b = subPlane (lineMeet a b) := by
  cases a <;> cases b <;> simp only [lineMeet,subPlane,mask_inter,inf_idem]
  · rw [inf_comm, slant_meet]
    split <;> simp [maskPlane, linePart]
  · rw [slant_meet]
    split <;> simp [maskPlane, linePart]

abbrev Four := Fibre × Fibre
abbrev Part := Submodule Scalar Four
abbrev Code := LineCode × LineCode

def part (a : Code) : Part := (subPlane a.1).prod (subPlane a.2)
def partCount (a : Code) := lineCount a.1 + lineCount a.2
def partMeet (a b : Code) : Code := (lineMeet a.1 b.1, lineMeet a.2 b.2)

theorem part_rank (a : Code) : finrank Scalar (part a) = partCount a := by
  unfold part partCount
  rw [(Submodule.prodEquiv _ _).finrank_eq, finrank_prod, sub_rank, sub_rank]

theorem part_meet (a b : Code) : part a ⊓ part b = part (partMeet a b) := by
  simp only [part,partMeet,Submodule.prod_inf_prod,sub_meet]

theorem part_le {a b : Code} (h : partMeet a b = a) : part a ≤ part b :=
  inf_eq_left.mp ((part_meet a b).trans (congrArg part h))

def twinMap : Fibre →ₗ[Scalar] Four := LinearMap.id.prod LinearMap.id
def twin : Part := twinMap.range

theorem twin_injective : Function.Injective twinMap :=
  fun _ _ h => congrArg Prod.fst h

theorem twin_rank : finrank Scalar twin = 2 := by
  rw [twin,LinearMap.finrank_range_of_inj twin_injective]
  simp [finrank_prod]

theorem twin_meet (a : Code) :
    finrank Scalar (↥(twin ⊓ part a : Part)) = lineCount (lineMeet a.1 a.2) := by
  have eq : twin ⊓ part a = (subPlane a.1 ⊓ subPlane a.2).map twinMap := by
    ext x
    constructor
    · intro h
      obtain ⟨s,rfl⟩ := LinearMap.mem_range.mp (show x ∈ twin from h.1)
      exact Submodule.mem_map.mpr ⟨s, Submodule.mem_prod.mp h.2,rfl⟩
    · intro h
      obtain ⟨s,hs,rfl⟩ := Submodule.mem_map.mp h
      exact ⟨LinearMap.mem_range.mpr ⟨s,rfl⟩,Submodule.mem_prod.mpr hs⟩
  rw [eq, ← (Submodule.equivMapOfInjective _ twin_injective _).finrank_eq, sub_meet, sub_rank]

end
end History
