module

public import SmithLayers.LocalWork

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework IsLocalRing SmithLayers.Integral SmithLayers.Measure
open scoped Pointwise
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B] [DecidableEq I] [DecidableEq J]
 (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
 (p : Nat.Primes) (u : Irreducible (p.val : R))

omit [IsDiscreteValuationRing R] [DecidableEq J] in
theorem split_specialization {A : Matrix J I ℤ} (a : Retracts A) (S : Submodule ℚ (I → ℚ)) :
    sp R (S.map (linear ℚ A)) = inputImage R A S := by
  obtain ⟨q,U,d,t,s⟩ := sp_frame S
  have k : Retracts (A * U) := by
    obtain ⟨L,e⟩ := a
    obtain ⟨P,f⟩ := d
    exact ⟨P*L, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc L,e,Matrix.one_mul,f]⟩
  rw [inputImage,s R,t,span,span,← LinearMap.range_comp,← product]
  rw [show LinearMap.range (linear ℚ (A*U)) = span ℚ (A*U) from rfl,split_sp R k,
    span,product,LinearMap.range_comp]

omit [DecidableEq J] [Fintype B] in
theorem split_observation {A : Matrix J I ℤ} (a : Retracts A)
    (S : Submodule ℚ (I → ℚ)) (T : Matrix B J ℤ) :
    read R T (S.map (linear ℚ A)) = read R (T*A) S := by
  rw [read,read,red_image,red_image,inputImage,split_specialization R a,inputImage,
    inputImage,← Submodule.map_comp,← product]

def firstBlock (I J : Type) [DecidableEq I] : Matrix I (I ⊕ J) ℤ := Matrix.fromCols 1 0

omit [DecidableEq I] in
theorem axis_rank : Module.finrank ℚ (axis I) = Fintype.card I := by
  classical
  let A := Matrix.fromRows (0 : Matrix I I ℤ) (1 : Matrix I I ℤ)
  have a : Retracts A := ⟨snd I I,by simp [A,snd,Matrix.fromCols_mul_fromRows]⟩
  have b : axis I = span ℚ A := by
    ext x
    rw [axis,box_rational,Submodule.mem_bot,and_iff_left (Submodule.mem_top)]
    change x ∘ Sum.inl = 0 ↔ ∃ y, linear ℚ A y = x
    have t (y : I → ℚ) : linear ℚ A y = Sum.elim (0 : I → ℚ) y := by
      rw [mv]
      have e : intMatrixCast ℚ A = Matrix.fromRows (0 : Matrix I I ℚ) (1 : Matrix I I ℚ) := by
        ext i j
        cases i <;> simp [intMatrixCast,A,Matrix.one_apply]
      rw [e,Matrix.fromRows_mulVec, Matrix.zero_mulVec,Matrix.one_mulVec]
    simp only [t]
    constructor
    · intro z
      refine ⟨x ∘ Sum.inr,?_⟩
      funext i
      cases i with
      | inl i => exact (congrFun z i).symm
      | inr => rfl
    rintro ⟨_,rfl⟩
    rfl
  rw [b,unit_rank ℚ a]

include u
theorem pair_readings (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ)) :
    let G := S.map (linear ℚ (Observer.embed A))
    read R (firstBlock I J) G = Module.finrank ℚ S ∧ read R (snd I J) G = read R A S := by
  intro G
  unfold G
  rw [split_observation R (Observer.embed_split A),split_observation R (Observer.embed_split A),
    firstBlock,snd,Observer.embed,Matrix.fromCols_mul_fromRows,Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_one,Matrix.one_mul,Matrix.zero_mul,add_zero,zero_add,and_true]
  rw [read,red_image,inputImage,identity,Submodule.map_id,reduction_rank R u]

theorem graph_control :
    let A := pairRow p Unit
    let G := linear ℚ (Observer.embed A)
    let s := firstBlock (Unit ⊕ Unit) Unit
    let t := snd (Unit ⊕ Unit) Unit
    (read R s ((axis Unit).map G),read R t ((axis Unit).map G)) = (1,0) ∧
    (read R s (Submodule.map G ⊤),read R t (Submodule.map G ⊤)) = (2,1) := by
  intro A G s t
  have a := pair_readings R p u A (axis Unit)
  have b := pair_readings R p u A ⊤
  obtain ⟨_,c,d⟩ := two_domains (I:=Unit) R p u
  unfold G s t
  rw [a.1,a.2,b.1,b.2,axis_rank,finrank_top,Module.finrank_pi,Fintype.card_sum,c,d,
    Fintype.card_unit]
  exact ⟨rfl,rfl⟩

end SmithLayers.Local
