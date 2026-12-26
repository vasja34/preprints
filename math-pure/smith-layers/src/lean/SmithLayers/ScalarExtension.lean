module

public import SmithLayers.KernelFrame

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework SmithLayers.Integral SmithLayers.Measure
variable {I J B C : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  (R : Type) [CommRing R]

variable {K : Type} [CommRing K]

omit [Fintype J] in
theorem natural (f : R →+* K) (A : Matrix J I ℤ) (x : I → R) :
    linear K A (f ∘ x) = f ∘ linear R A x := by
  funext j
  rw [mv,mv, Function.comp_apply, RingHom.map_mulVec]
  congr 2
  ext i k
  simp [intMatrixCast]

omit [Fintype J] in
theorem null_iff (f : R →+* K) (a : Function.Injective f) (A : Matrix J I ℤ) (x : I → R) :
    x ∈ null R A ↔ f ∘ x ∈ null K A := by
  rw [null,null,LinearMap.mem_ker,LinearMap.mem_ker,natural]
  simp only [funext_iff,Function.comp_apply,Pi.zero_apply]
  exact forall_congr' fun j => (show linear R A x j = 0 ↔ f (linear R A x j) = 0 from
    (a.eq_iff (a := linear R A x j) (b := 0)).symm.trans (by rw [map_zero]))

def scalarSpan (K : Type) [Field K] [CharZero K] (S : Submodule ℚ (I → ℚ)) :=
  Submodule.span K ((fun x : I → ℚ => Rat.castHom K ∘ x) '' (S : Set (I → ℚ)))

omit [Fintype I] in
theorem spans (K : Type) [Field K] [CharZero K] (U : Matrix I B ℤ) :
    scalarSpan K (span ℚ U) = span K U := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,natural ℚ (Rat.castHom K) U x⟩
  unfold span linear
  rw [Matrix.range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  apply Submodule.subset_span
  refine ⟨_, ⟨Pi.single b 1,rfl⟩,?_⟩
  funext i
  simp [intMatrixCast]

theorem field_identity (F : Type) [Field F] [CharZero F] (S : Submodule ℚ (I → ℚ)) :
    sp F S = scalarSpan F S := by
  classical
  obtain ⟨q,U,_,e,k⟩ := sp_frame S
  rw [k F,← spans,← e]

/-- The equation definition is exactly the intersection of the extended
rational span with the integral box in the stated fraction field. -/
theorem fraction (F : Type) [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
    (S : Submodule ℚ (I → ℚ)) (x : I → R) :
    x ∈ sp R S ↔ algebraMap R F ∘ x ∈ scalarSpan F S := by
  rw [← field_identity]
  exact null_iff R _ (IsFractionRing.injective R F) _ _

variable [IsDomain R] [CharZero R]

theorem image_inclusion (S : Submodule ℚ (I → ℚ)) (A : Matrix J I ℤ) :
    (sp R S).map (linear R A) ≤ sp R (S.map (linear ℚ A)) := by
  let C := equation (S.map (linear ℚ A))
  have e : null ℚ (equation S) ≤ null ℚ (C * A) := by
    rw [on_rational,null,product,LinearMap.ker_comp, ← null,Submodule.map_le_iff_le_comap.symm]
    exact (on_rational _).ge
  have c := follows R _ _ e
  unfold null at c
  rw [product,LinearMap.ker_comp] at c
  exact Submodule.map_le_iff_le_comap.mpr c

end SmithLayers.Local
