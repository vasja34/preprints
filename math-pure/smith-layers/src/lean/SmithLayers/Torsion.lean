module

public import SmithLayers.Smith

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup L]

abbrev Tor (A : Type) [AddCommGroup A] := ↥(AddCommGroup.torsion A)

def saturation (H : AddSubgroup A) : AddSubgroup A :=
  (AddCommGroup.torsion (A ⧸ H)).comap (QuotientAddGroup.mk' H)

theorem sat_iff (H : AddSubgroup A) (x : A) :
    x ∈ saturation H ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ H := by
  rw [saturation, AddSubgroup.mem_comap, AddCommGroup.mem_torsion,
    isOfFinAddOrder_iff_zsmul_eq_zero]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [← map_zsmul,QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

theorem inside_sat (H : AddSubgroup A) : H ≤ saturation H := by
  intro x h
  exact (sat_iff _ _).mpr ⟨1,one_ne_zero,by simpa using h⟩

def iso_quot (H : AddSubgroup A) (f : A →+ C) (sur : Function.Surjective f)
    (ker : ∀ x, x ∈ H ↔ f x = 0) : (A ⧸ H) ≃+ C :=
  (QuotientAddGroup.quotientAddEquivOfEq (show H = f.ker from AddSubgroup.ext ker)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f sur)

def sat_quot (H : AddSubgroup A) :
    ((saturation H) ⧸ H.addSubgroupOf (saturation H)) ≃+ Tor (A ⧸ H) := by
  let u : saturation H →+ Tor (A ⧸ H) :=
    ((QuotientAddGroup.mk' H).comp (saturation H).subtype).codRestrict _ (fun x => x.property)
  refine iso_quot _ u ?_ ?_
  · intro z
    obtain ⟨x,e⟩ := QuotientAddGroup.mk'_surjective H z.val
    exact ⟨⟨x,show (QuotientAddGroup.mk' H x) ∈ AddCommGroup.torsion _ from
      e.symm ▸ z.property⟩,Subtype.ext e⟩
  intro x
  rw [← Subtype.val_inj]
  exact (QuotientAddGroup.eq_zero_iff (N := H) x.val).symm

theorem sat_index (H : AddSubgroup A) :
    H.relIndex (saturation H) = Nat.card (Tor (A ⧸ H)) := by
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]
  exact Nat.card_congr (sat_quot H).toEquiv

theorem torsion_map (f : A →+ C) {x : A} (h : x ∈ AddCommGroup.torsion A) :
    f x ∈ AddCommGroup.torsion C := by
  rw [AddCommGroup.mem_torsion,isOfFinAddOrder_iff_nsmul_eq_zero] at h ⊢
  obtain ⟨n,p,u⟩ := h
  exact ⟨n,p,by rw [← map_nsmul,u,map_zero]⟩

def tor_congr (f : A ≃+ C) : Tor A ≃+ Tor C where
  toFun x := ⟨f x.val, torsion_map f.toAddMonoidHom x.property⟩
  invFun x := ⟨f.symm x.val,torsion_map f.symm.toAddMonoidHom x.property⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv x := Subtype.ext (f.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

theorem tor_int (I : Type) {x : I → ℤ} (h : x ∈ AddCommGroup.torsion (I → ℤ)) :
    x = 0 := by
  rw [AddCommGroup.mem_torsion,isOfFinAddOrder_iff_zsmul_eq_zero] at h
  obtain ⟨n,a,t⟩ := h
  funext i
  have u := congrFun t i
  exact (mul_eq_zero.mp (show n * x i = 0 from u)).resolve_left a

def tor_product (C : Type) [AddCommGroup C] [Finite C] (I : Type) :
    Tor (C × (I → ℤ)) ≃+ C where
  toFun x := x.val.1
  invFun y := ⟨(y,0), torsion_map (AddMonoidHom.inl C (I → ℤ))
    ((AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_of_finite y))⟩
  left_inv x := Subtype.ext (Prod.ext rfl
    (tor_int I (torsion_map (AddMonoidHom.snd _ _) x.property)).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl

end SmithLayers.Integral
