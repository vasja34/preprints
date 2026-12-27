module

public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic

@[expose] public section
noncomputable section

/-! Index operations used below, with no division by a possibly infinite index. -/

namespace SmithEntropy.Index

open AddSubgroup
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem enlarge {A B W : AddSubgroup X} (ab : A ≤ B) (cross : B ⊓ W ≤ A) :
    (A ⊔ W).relIndex (B ⊔ W) = A.relIndex B := by
  have e : (A ⊔ W) ⊓ B = A := by
    refine le_antisymm ?_ (le_inf le_sup_left ab)
    rintro x ⟨hx,b⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
    exact A.add_mem hy (cross ⟨by simpa using B.sub_mem b (ab hy) ,hz⟩)
  calc
    _ = (A ⊔ W).relIndex (B ⊔ (A ⊔ W)) := by rw [← sup_assoc, sup_eq_left.mpr ab]
    _ = A.relIndex B := by rw [relIndex_sup_right, ← inf_relIndex_right, e]

theorem addition (A : AddSubgroup X) (f : Y →+ X) (L : AddSubgroup Y) :
    (A ⊔ L.map f).relIndex (A ⊔ f.range) = (A.comap f ⊔ L).index := by
  have e : (A ⊔ L.map f).comap f = A.comap f ⊔ L := by
    ext x
    change f x ∈ A ⊔ L.map f ↔ _
    constructor
    · intro h
      obtain ⟨a,ha,_,⟨y,hy,rfl⟩,eq⟩ := mem_sup.mp h
      exact mem_sup.mpr ⟨x-y,by change f (x-y) ∈ A; rw [map_sub, ← eq, add_sub_cancel_right]
                                exact ha,y,hy,sub_add_cancel _ _⟩
    · intro h
      obtain ⟨a,ha,y,hy,rfl⟩ := mem_sup.mp h
      rw [map_add]
      exact mem_sup.mpr ⟨_,ha,_,mem_map_of_mem f hy,rfl⟩
  have le : L.map f ≤ f.range := by rw [AddMonoidHom.range_eq_map]; exact map_mono le_top
  rw [← e,← relIndex_top_right,relIndex_comap,← AddMonoidHom.range_eq_map,← relIndex_sup_right f.range,
    sup_comm f.range, sup_assoc, sup_eq_right.mpr le]

def copies (I : Type) (A : AddSubgroup X) : AddSubgroup (I → X) :=
  AddSubgroup.pi Set.univ (fun _ => A)

@[simp] theorem mem_copies {I : Type} {A : AddSubgroup X} {x : I → X} :
    x ∈ copies I A ↔ ∀ i, x i ∈ A := by
  simp [copies,mem_pi]

theorem power (I : Type) [Fintype I] (A B : AddSubgroup X) :
    (copies I A).relIndex (copies I B) = (A.relIndex B) ^ Fintype.card I := by
  let f : (I → B) →+ (I → X) := {
    toFun := fun x i => x i
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  have a : (copies I A).comap f = copies I (A.addSubgroupOf B) := by
    ext x; rw [mem_comap,mem_copies,mem_copies]; rfl
  have b : map f ⊤ = copies I B := by
    ext x; rw [mem_copies]
    constructor
    · rintro ⟨y,_,rfl⟩ i; exact (y i).property
    · intro h; exact ⟨fun i => ⟨x i,h i⟩,trivial,rfl⟩
  rw [← b,← relIndex_comap,a,relIndex_top_right,copies,index_pi,Finset.prod_const,Finset.card_univ]
  rfl

theorem pair (A B : AddSubgroup X) (C D : AddSubgroup Y) :
    (A.prod C).relIndex (B.prod D) = A.relIndex B * C.relIndex D := by
  let f := B.subtype.prodMap D.subtype
  have a : (A.prod C).comap f = (A.addSubgroupOf B).prod (C.addSubgroupOf D) := by
    ext x; rfl
  have b : map f ⊤ = B.prod D := by
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩; exact ⟨y.1.property,y.2.property⟩
    · intro h; exact ⟨(⟨x.1,h.1⟩,⟨x.2,h.2⟩),trivial,rfl⟩
  rw [← b,← relIndex_comap,a,relIndex_top_right,index_prod]
  rfl

end SmithEntropy.Index
