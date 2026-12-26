module

public import SmithLayers.Equations

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework SmithLayers.Integral SmithLayers.Measure
variable {I J B C : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (R : Type) [CommRing R]

omit [Fintype J] in
theorem supported (U : Matrix J I ℤ) (P : I → Prop) [DecidablePred P]
    (x : I → R) (e : ∀ i, ¬ P i → x i = 0) :
    linear R U x = linear R (U.submatrix id (fun i : {i // P i} => i.val))
      (fun i => x i.val) := by
  funext j
  rw [mv,mv,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct,← Fintype.sum_subtype_add_sum_subtype P]
  have z (i : {i // ¬ P i}) : x i.val = 0 := e _ i.property
  simp only [z,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

variable [DecidableEq I]

def RightChange (A : Matrix J I ℤ) (V : Matrix I I ℤ) (q : I → ℤ) :=
  ∃ (W : Matrix I I ℤ) (X : Matrix I J ℤ) (Y : Matrix J I ℤ),
    V * W = 1 ∧ W * V = 1 ∧ X * (A * V) = Matrix.diagonal q ∧
      Y * Matrix.diagonal q = A * V

abbrev Blanks (q : I → ℤ) := {i : I // q i = 0}
def freeFrame (V : Matrix I I ℤ) (q : I → ℤ) := V.submatrix id (fun i : Blanks q => i.val)

variable {A : Matrix J I ℤ} {V : Matrix I I ℤ} {q : I → ℤ}

theorem RightChange.split (a : RightChange A V q) : Retracts (freeFrame V q) := by
  obtain ⟨W,_,_,_,w,_⟩ := a
  refine ⟨W.submatrix (fun i : Blanks q => i.val) id,?_⟩
  rw [freeFrame,← Matrix.submatrix_mul W V _ id _ Function.bijective_id,w,
    Matrix.submatrix_one _ Subtype.val_injective]

theorem RightChange.exact [IsDomain R] [CharZero R] (a : RightChange A V q) :
    null R A = span R (freeFrame V q) := by
  obtain ⟨W,X,Y,v,_,e,b⟩ := a
  have t : A * freeFrame V q = 0 := by
    have s := Matrix.submatrix_mul A V id id (fun i : Blanks q => i.val) Function.bijective_id
    rw [Matrix.submatrix_id_id, ← b] at s
    rw [freeFrame, ← s]
    ext i j
    rw [Matrix.submatrix_apply,Matrix.mul_diagonal,j.property,mul_zero,Matrix.zero_apply]
  apply le_antisymm
  · intro x h
    change linear R A x = 0 at h
    let y := linear R W x
    have r : linear R V y = x := by
      dsimp only [y]
      rw [← LinearMap.comp_apply,← product,v,mv,cast_id,Matrix.one_mulVec]
    have g : linear R (Matrix.diagonal q) y = 0 := by
      rw [← e,product,product,LinearMap.comp_apply,LinearMap.comp_apply,r,h,map_zero]
    have z (i : I) (ne : ¬ q i = 0) : y i = 0 := by
      have l := congrFun g i
      rw [mv,cast_diag, Matrix.mulVec_diagonal,Pi.zero_apply] at l
      exact (mul_eq_zero.mp l).resolve_left (Int.cast_ne_zero.mpr ne)
    exact ⟨fun i => y i.val,(supported R V (fun i => q i = 0) y z).symm.trans r⟩
  rintro _ ⟨x,rfl⟩
  change linear R A (linear R (freeFrame V q) x) = 0
  rw [← LinearMap.comp_apply,← product,t,mv,cast_nil,Matrix.zero_mulVec]

theorem frame (A : Matrix J I ℤ) : ∃ (V : Matrix I I ℤ) (q : I → ℤ), RightChange A V q := by
  obtain ⟨q,s⟩ := smith_exists A
  obtain ⟨V,W,X,Y,u,v,e,b⟩ := s.1.reform
  exact ⟨V,q,W,X,Y,u,v,e,b⟩


section
open scoped Pointwise
omit [DecidableEq I]
variable [IsDomain R] [CharZero R]

omit [Fintype C] in
theorem follows (A : Matrix J I ℤ) (G : Matrix C I ℤ)
    (e : null ℚ A ≤ null ℚ G) : null R A ≤ null R G := by
  classical
  obtain ⟨V,t,k⟩ := frame A
  rw [k.exact ℚ] at e
  rw [k.exact R]
  exact transport_zero R _ _ e

theorem monotone {S T : Submodule ℚ (I → ℚ)} (e : S ≤ T) : sp R S ≤ sp R T :=
  follows R _ _ (by rw [on_rational,on_rational]; exact e)

theorem equations_commute (A : Matrix J I ℤ) : sp R (null ℚ A) = null R A :=
  le_antisymm (follows R _ _ (on_rational _).le) (follows R _ _ (on_rational _).ge)

end
theorem sp_frame (S : Submodule ℚ (I → ℚ)) : ∃ (q : I → ℤ) (U : Matrix I (Blanks q) ℤ),
    Retracts U ∧ S = span ℚ U ∧
    ∀ (K : Type) [CommRing K] [IsDomain K] [CharZero K], sp K S = span K U := by
  classical
  obtain ⟨V,t,k⟩ := frame (equation S)
  exact ⟨t,freeFrame V t,k.split,(on_rational S).symm.trans (k.exact ℚ),fun K _ _ _ => k.exact K⟩

section
open scoped Pointwise
omit [DecidableEq I]
variable [IsDomain R] [CharZero R]
theorem sp_rank (S : Submodule ℚ (I → ℚ)) : Module.finrank R (sp R S) = Module.finrank ℚ S := by
  classical
  obtain ⟨q,U,k,b,a⟩ := sp_frame S
  rw [a R,b,unit_rank R k,unit_rank ℚ k]

theorem sp_top : sp R (⊤ : Submodule ℚ (I → ℚ)) = ⊤ := by
  have t (K : Type) [CommRing K] : null K (0 : Matrix I I ℤ) = ⊤ := by
    apply top_unique
    intro x _
    rw [null,LinearMap.mem_ker,mv,cast_nil,Matrix.zero_mulVec]
  rw [← t ℚ,equations_commute,t]

omit [CharZero R]
theorem sp_sat (S : Submodule ℚ (I → ℚ)) {c : R} (a : c ≠ 0) (x : I → R) :
    c • x ∈ sp R S ↔ x ∈ sp R S := by
  unfold sp null
  rw [LinearMap.mem_ker, map_smul,smul_eq_zero,or_iff_right a,LinearMap.mem_ker]

theorem sp_pure (S : Submodule ℚ (I → ℚ)) {π : R} (a : π ≠ 0) (n : ℕ) :
    sp R S ⊓ level π n = π ^ n • (sp R S) := by
  ext x
  rw [Submodule.mem_inf,level,Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨b,y,_,rfl⟩
    exact ⟨y,(sp_sat R S (pow_ne_zero _ a) y).mp b,rfl⟩
  rintro ⟨y,h,rfl⟩
  exact ⟨Submodule.smul_mem _ _ h,y,Submodule.mem_top,rfl⟩

end

end SmithLayers.Local
