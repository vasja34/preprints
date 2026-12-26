module

public import SmithLayers.TwoPins
public import SmithLayers.DualCuts

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor Matrix
variable {I E : Type} [Fintype I] {A B C : Matrix E I ℤ}

abbrev Joined (A B C : Matrix E I ℤ) := fromCols (fromCols A B) C
abbrev Relations (A B C : Matrix E I ℤ) := ↥(Joined A B C).mulVecLin.ker
abbrev Primal (A B C : Matrix E I ℤ) := Defect (columns A) (columns B) (columns C)
abbrev U (A B C : Matrix E I ℤ) := domain (columns A) (columns B) (columns C)

def xa (x : (I ⊕ I) ⊕ I → ℤ) (i : I) := x (.inl (.inl i))
def xb (x : (I ⊕ I) ⊕ I → ℤ) (i : I) := x (.inl (.inr i))
def xc (x : (I ⊕ I) ⊕ I → ℤ) (i : I) := x (.inr i)

theorem joint_zero (s : Relations A B C) :
    A.mulVec (xa s.val) + B.mulVec (xb s.val) + C.mulVec (xc s.val) = 0 := by
  have h : (Joined A B C).mulVecLin s.val = 0 := s.property
  change (fromCols (fromCols A B) C).mulVec s.val = 0 at h
  rw [fromCols_mulVec,fromCols_mulVec] at h
  exact h

theorem split_ends (s : Relations A B C) :
    A.mulVec (xa s.val) = -(B.mulVec (xb s.val) + C.mulVec (xc s.val)) := by
  rw [eq_neg_iff_add_eq_zero,←add_assoc]
  exact joint_zero s

def relation_image (A B C : Matrix E I ℤ) : Relations A B C →+ U A B C :=
  AddMonoidHom.mk' (fun s => ⟨A.mulVec (xa s.val),⟨xa s.val,rfl⟩,by
    rw [split_ends s]
    exact AddSubgroup.neg_mem _ (AddSubgroup.mem_sup.mpr
      ⟨_,⟨xb s.val,rfl⟩,_,⟨xc s.val,rfl⟩,rfl⟩)⟩)
    (fun _ _ => Subtype.ext (A.mulVec_add _ _))

theorem image_onto (A B C : Matrix E I ℤ) :
    Function.Surjective (relation_image A B C) := by
  rintro ⟨_,⟨a,rfl⟩,h⟩
  obtain ⟨_,⟨b,rfl⟩,_,⟨c,rfl⟩,e⟩ := AddSubgroup.mem_sup.mp h
  refine ⟨⟨Sum.elim (Sum.elim a (-b)) (-c),?_⟩,rfl⟩
  rw [LinearMap.mem_ker,mulVecLin_apply,Joined,fromCols_mulVec,fromCols_mulVec]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,mulVec_neg]
  rw [mulVecLin_apply,mulVecLin_apply,mulVecLin_apply] at e
  rw [←e]
  abel

variable [Fintype E]

theorem image_inj [DecidableEq I] (a : Retracts A) (b : Retracts B) (c : Retracts C)
    (bc : Disjoint (columns B) (columns C)) : Function.Injective (relation_image A B C) := by
  have t (s : Relations A B C) (e : relation_image A B C s = 0) : s = 0 := by
    have ea : A.mulVec (xa s.val) = 0 := congrArg Subtype.val e
    have z := joint_zero s
    rw [ea,zero_add] at z
    have eb : B.mulVec (xb s.val) = 0 := by
      refine AddSubgroup.disjoint_def.mp bc ⟨xb s.val,rfl⟩ ?_
      rw [eq_neg_of_add_eq_zero_left z]
      exact (columns C).neg_mem ⟨xc s.val,rfl⟩
    rw [eb,zero_add] at z
    have i := retract_injective a (ea.trans (mulVec_zero A).symm)
    have j := retract_injective b (eb.trans (mulVec_zero B).symm)
    have k := retract_injective c (z.trans (mulVec_zero C).symm)
    apply Subtype.ext
    funext l
    rcases l with (l|l)|l
    · exact congrFun i l
    · exact congrFun j l
    exact congrFun k l
  exact fun s u e => sub_eq_zero.mp (t _ (by rw [map_sub,e,sub_self]))

def primal_equiv [DecidableEq I] (a : Retracts A) (b : Retracts B) (c : Retracts C)
    (ab : Disjoint (columns A) (columns B)) (ac : Disjoint (columns A) (columns C))
    (bc : Disjoint (columns B) (columns C)) : Primal A B C ≃+ Relations A B C := by
  let e := AddEquiv.ofBijective (relation_image A B C) ⟨image_inj a b c bc,image_onto A B C⟩
  refine (iso_quot _ (AddMonoidHom.id (U A B C)) Function.surjective_id ?_).trans e.symm
  intro x
  unfold old
  rw [ab.eq_bot,ac.eq_bot,sup_bot_eq,AddSubgroup.mem_addSubgroupOf,AddSubgroup.mem_bot]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

end SmithLayers.Pins
