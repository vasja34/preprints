module

public import SmithLayers.ScalarExtension

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework SmithLayers.Integral SmithLayers.Measure
variable {I J B C : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (R : Type) [CommRing R]

omit [Fintype B] in
theorem side (A : Matrix B I ℤ) (D : Matrix B J ℤ) (x : I ⊕ J → R) :
    linear R (A.fromCols D) x = linear R A (x ∘ Sum.inl) + linear R D (x ∘ Sum.inr) := by
  rw [mv,mv,mv,cast_cols,Matrix.fromCols_mulVec]

omit [Fintype J] [Fintype B] in
theorem above (A : Matrix J I ℤ) (D : Matrix B I ℤ) (x : I → R) :
    x ∈ null R (A.fromRows D) ↔ x ∈ null R A ∧ x ∈ null R D := by
  have s : intMatrixCast R (A.fromRows D) =
      Matrix.fromRows (intMatrixCast R A) (intMatrixCast R D) := by
    ext j i
    cases j <;> rfl
  simp only [null,LinearMap.mem_ker,mv,s, Matrix.fromRows_mulVec, funext_iff,Pi.zero_apply,
    Sum.forall, Sum.elim_inl, Sum.elim_inr]

def block (A : Matrix B I ℤ) (D : Matrix C J ℤ) :=
  Matrix.fromRows (Matrix.fromCols A 0) (Matrix.fromCols 0 D)

omit [Fintype B] [Fintype C] in
theorem both (A : Matrix B I ℤ) (D : Matrix C J ℤ) (x : I ⊕ J → R) :
    x ∈ null R (block A D) ↔ x ∘ Sum.inl ∈ null R A ∧ x ∘ Sum.inr ∈ null R D := by
  rw [block,above]
  simp only [null,LinearMap.mem_ker,mv,cast_cols,Matrix.fromCols_mulVec,cast_nil,Matrix.zero_mulVec,add_zero,zero_add]

def box (S : Submodule ℚ (I → ℚ)) (T : Submodule ℚ (J → ℚ)) :=
  null ℚ (block (equation S) (equation T))

variable [IsDomain R] [CharZero R]

theorem box_spec (S : Submodule ℚ (I → ℚ)) (T : Submodule ℚ (J → ℚ)) (x : I ⊕ J → R) :
    x ∈ sp R (box S T) ↔ x ∘ Sum.inl ∈ sp R S ∧ x ∘ Sum.inr ∈ sp R T := by
  rw [box,equations_commute,both]; rfl

omit [IsDomain R] [CharZero R] in
theorem box_rational (S : Submodule ℚ (I → ℚ)) (T : Submodule ℚ (J → ℚ)) (x : I ⊕ J → ℚ) :
    x ∈ box S T ↔ x ∘ Sum.inl ∈ S ∧ x ∘ Sum.inr ∈ T := by
  rw [box,both,on_rational,on_rational]

omit [Fintype B] in
theorem plus_image (A : Matrix B I ℤ) (D : Matrix B J ℤ)
    (S : Submodule ℚ (I → ℚ)) (T : Submodule ℚ (J → ℚ)) :
    (sp R (box S T)).map (linear R (A.fromCols D)) =
      (sp R S).map (linear R A) ⊔ (sp R T).map (linear R D) := by
  ext x
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨z,h,rfl⟩
    change z ∈ sp R (box S T) at h
    rw [box_spec] at h
    exact ⟨_,⟨_,h.1,rfl⟩,_,⟨_,h.2,rfl⟩,(side R A D z).symm⟩
  rintro ⟨_,⟨v,h,rfl⟩,_,⟨w,k,rfl⟩,rfl⟩
  exact ⟨Sum.elim v w,(box_spec _ _ _ _).mpr ⟨h,k⟩,side R _ _ _⟩

def solve (S : Submodule ℚ (I → ℚ)) (T : Submodule ℚ (J → ℚ))
    (A : Matrix B I ℤ) (D : Matrix B J ℤ) :=
  null ℚ (Matrix.fromRows (equation (box S T)) (A.fromCols D))

theorem solve_spec (S : Submodule ℚ (I → ℚ)) (T : Submodule ℚ (J → ℚ))
    (A : Matrix B I ℤ) (D : Matrix B J ℤ) (x : I ⊕ J → R) :
    x ∈ sp R (solve S T A D) ↔ x ∘ Sum.inl ∈ sp R S ∧ x ∘ Sum.inr ∈ sp R T ∧
      linear R A (x ∘ Sum.inl) + linear R D (x ∘ Sum.inr) = 0 := by
  rw [solve,equations_commute,above,← sp,box_spec,and_assoc,null,LinearMap.mem_ker,side]

def snd (I J : Type) [DecidableEq J] : Matrix J (I ⊕ J) ℤ := Matrix.fromCols 0 1

omit [IsDomain R] [CharZero R] in
theorem last [DecidableEq J] (x : I ⊕ J → R) :
    linear R (snd I J) x = x ∘ Sum.inr := by
  rw [snd,side,mv,mv,cast_nil,cast_id,Matrix.zero_mulVec,zero_add,Matrix.one_mulVec]

theorem projected [DecidableEq J] (S : Submodule ℚ (I → ℚ)) (T : Submodule ℚ (J → ℚ))
    (A : Matrix B I ℤ) (D : Matrix B J ℤ) :
    (sp R (solve S T A D)).map (linear R (snd I J)) =
      sp R T ⊓ ((sp R S).map (linear R A)).comap (linear R D) := by
  ext y
  constructor
  · rintro ⟨x,h,rfl⟩
    rw [last,Submodule.mem_inf,Submodule.mem_comap]
    obtain ⟨s,t,a⟩ := (solve_spec _ _ _ _ _ _).mp h
    exact ⟨t,_,(sp R S).neg_mem s,by rw [map_neg,eq_neg_of_add_eq_zero_left a,neg_neg]⟩
  rintro ⟨t,x,h,r⟩
  refine ⟨Sum.elim (-x) y,(solve_spec _ _ _ _ _ _).mpr ⟨(sp R S).neg_mem h,t,?_⟩,last _ _⟩
  rw [Sum.elim_comp_inl,Sum.elim_comp_inr,map_neg,r,neg_add_cancel]

end SmithLayers.Local
