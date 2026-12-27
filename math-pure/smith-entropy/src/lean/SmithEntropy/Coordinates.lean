module

public import SmithEntropy.Gluing

@[expose] public section
noncomputable section

/-! Recover the gluing data from an arbitrary subdirect lattice after choosing integral bases on both projections. -/

namespace SmithEntropy

open AddSubgroup Function
variable {I J G : Type} [AddCommGroup G]
variable {R : Type} {n : ℕ}
open scoped Classical

theorem present (A : AddSubgroup (Ambient I J))
    (h : ∀ x, ∃ y, (x,y) ∈ A) (k : ∀ y, ∃ x, (x,y) ∈ A) :
    ∃ g : Gluing I J (Ambient I J ⧸ A), g.lattice = A := by
  let f := QuotientAddGroup.mk' A
  let l := f.comp (AddMonoidHom.inl (I → ℤ) (J → ℤ))
  let r := -(f.comp (AddMonoidHom.inr (I → ℤ) (J → ℤ)))
  have z (b : Ambient I J) (hb : b ∈ A) : f b = 0 := (QuotientAddGroup.eq_zero_iff b).mpr hb
  have hl : Surjective l := by
    intro b
    obtain ⟨⟨x,y⟩,rfl⟩ := QuotientAddGroup.mk'_surjective A b
    obtain ⟨w,hw⟩ := k y
    refine ⟨x-w,?_⟩
    change f (x-w,0) = f (x,y)
    rw [show (x-w,0) = (x,y)-(w,y) by simp, map_sub,z _ hw,sub_zero]
  have hr : Surjective r := by
    intro b
    obtain ⟨⟨x,y⟩,rfl⟩ := QuotientAddGroup.mk'_surjective A b
    obtain ⟨w,hw⟩ := h x
    refine ⟨w-y,?_⟩
    change -f (0,w-y) = f (x,y)
    rw [show (0,w-y) = (x,w)-(x,y) by simp,map_sub,z _ hw,zero_sub,neg_neg]
  let g : Gluing I J (Ambient I J ⧸ A) := ⟨l,r,hl,hr⟩
  refine ⟨g,?_⟩
  have eq : g.difference = f := by
    ext1 a
    change f (a.1,0) - -f (0,a.2) = f a
    rw [sub_neg_eq_add,←map_add]
    simp
  rw [Gluing.lattice,eq]
  exact QuotientAddGroup.ker_mk' _

end SmithEntropy
