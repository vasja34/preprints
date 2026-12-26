module

public import SmithLayers.TestColumns

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor Matrix
variable {I E : Type} [Fintype I] {A B C : Matrix E I ℤ} [Fintype E]

abbrev DualSide (A B C : Matrix E I ℤ) := Defect (perp A) (perp B) (perp C)
abbrev Middle (A B C : Matrix E I ℤ) := domain (perp A) (perp B) (perp C)

def triple (a b c : I → ℤ) := Sum.elim (Sum.elim a b) c

omit [Fintype I] [Fintype E] in
theorem coordinates (f : Form E) :
    values (Joined A B C) f = triple (values A f) (values B f) (values C f) := by
  funext i
  rcases i with (i|i)|i <;> rfl

def onlyB (B : Matrix E I ℤ) : Form E →+ ((I ⊕ I) ⊕ I → ℤ) :=
  AddMonoidHom.mk' (fun f => triple 0 (values B f) 0)
    (by intro a b; funext i; rcases i with (i|i)|i <;> simp [triple])

omit [Fintype I] in
theorem in_transpose (z : (I ⊕ I) ⊕ I → ℤ) :
    z ∈ columns (Joined A B C).transpose ↔
      ∃ f : Form E, triple (values A f) (values B f) (values C f) = z := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨linearForm x,by rw [mulVecLin_apply,transposed,coordinates]⟩
  rintro ⟨f,h⟩
  obtain ⟨x,rfl⟩ := realize f
  exact ⟨x,by rw [mulVecLin_apply,transposed,coordinates,h]⟩

def middleMap (A B C : Matrix E I ℤ) :
    Middle A B C →+ Coker (Joined A B C).transpose :=
  (QuotientAddGroup.mk' _).comp ((onlyB B).comp (Middle A B C).subtype)

theorem middle_ker (x : Middle A B C) :
    x ∈ old (perp A) (perp B) (perp C) ↔ middleMap A B C x = 0 := by
  change x.val ∈ (perp A ⊓ perp B) ⊔ (perp A ⊓ perp C) ↔
    QuotientAddGroup.mk' (columns (Joined A B C).transpose) (onlyB B x.val) = 0
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,in_transpose]
  constructor
  · intro h
    obtain ⟨a,p,b,q,z⟩ := AddSubgroup.mem_sup.mp h
    refine ⟨b,?_⟩
    change triple _ _ _ = triple 0 (values B x.val) 0
    rw [←z,map_add,(perp_iff _).mp p.2,zero_add,(perp_iff _).mp q.1,(perp_iff _).mp q.2]
  rintro ⟨f,e⟩
  have a : f ∈ perp A := (perp_iff _).mpr (funext fun i => congrFun e (.inl (.inl i)))
  have b : values B f = values B x.val := funext fun i => congrFun e (.inl (.inr i))
  have c : f ∈ perp C := (perp_iff _).mpr (funext fun i => congrFun e (.inr i))
  exact AddSubgroup.mem_sup.mpr ⟨x.val-f,⟨(perp A).sub_mem x.property.1 a,
    (perp_iff _).mpr (by rw [map_sub,b,sub_self])⟩,f,⟨a,c⟩,sub_add_cancel _ _⟩

theorem middle_onto [DecidableEq I] (a : Retracts A) (b : Retracts B) (c : Retracts C)
    (ab : Separated (columns A) (columns B)) (ac : Separated (columns A) (columns C))
    (bc : Separated (columns B) (columns C)) : Function.Surjective (middleMap A B C) := by
  intro z
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (columns (Joined A B C).transpose) z
  obtain ⟨f,fa⟩ := lift_values a (xa v)
  obtain ⟨g,ga,gc⟩ := restricted c ac (xc v-values C f)
  let k := f+g
  have ka : values A k = xa v := by rw [show k=f+g from rfl,map_add,(perp_iff _).mp ga,fa,add_zero]
  have kc : values C k = xc v := by rw [show k=f+g from rfl,map_add,gc,add_sub_cancel]
  obtain ⟨h,ha,hb⟩ := restricted b ab (xb v-values B k)
  refine ⟨⟨h,ha,by rw [dual_covers bc];trivial⟩,?_⟩
  apply QuotientAddGroup.eq.mpr
  apply (in_transpose _).mpr
  refine ⟨k,?_⟩
  change triple _ _ _ = -triple 0 (values B h) 0 + v
  rw [ka,kc,hb]
  funext i
  rcases i with (i|i)|i <;> simp [triple,xa,xb,xc]

def dual_equiv [DecidableEq I] (a : Retracts A) (b : Retracts B) (c : Retracts C)
    (ab : Separated (columns A) (columns B)) (ac : Separated (columns A) (columns C))
    (bc : Separated (columns B) (columns C)) : DualSide A B C ≃+ Coker (Joined A B C).transpose :=
  iso_quot _ _ (middle_onto a b c ab ac bc) middle_ker

end SmithLayers.Pins
