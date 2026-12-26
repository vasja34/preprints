module

public import SmithLayers.Powers
public import SmithLayers.Prepared
public import SmithLayers.Normalization

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework IsLocalRing SmithLayers.Integral SmithLayers.Measure
open scoped Pointwise
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
 (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
 (p : Nat.Primes) (u : Irreducible (p.val : R))

variable [CharZero R] (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ))

def upper (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ)) := sp R (S.map (linear ℚ A))

omit [IsDiscreteValuationRing R] in
theorem realized : ∃ (q : I → ℤ) (U : Matrix I (Blanks q) ℤ),
    inputImage R A S = span R (A * U) ∧ upper R A S = sp R (span ℚ (A * U)) := by
  classical
  obtain ⟨q,U,_,t,s⟩ := sp_frame S
  refine ⟨q,U,?_,?_⟩
  · rw [inputImage,s R,span,span,product,LinearMap.range_comp]
  rw [upper,t,span,span,product,LinearMap.range_comp]

include u

theorem image_finite : rel (upper R A S) (inputImage R A S) ≠ ⊤ := by
  classical
  obtain ⟨q,U,t,k⟩ := realized R A S
  obtain ⟨b,g⟩ := smith_exists (A * U)
  rw [t,k,local_length R p u g]
  exact WithTop.coe_ne_top

theorem rank_image : Module.finrank R (inputImage R A S) =
    Module.finrank ℚ (S.map (linear ℚ A)) := by
  have z := (finite_iff u _ _).mp (image_finite R p u A S)
  have a : inputImage R A S ≤ upper R A S := image_inclusion R S A
  rw [sup_eq_left.mpr a, upper,sp_rank] at z
  exact z.symm

theorem stationary (W : Submodule ℚ (I → ℚ)) (i : ℕ) :
    (meter u I).readAt (sp R W) i = Module.finrank ℚ W := by
  have e : lift (p.val:R) (sp R W) = sp R W := by ext x; exact sp_sat R W u.ne_zero x
  change Module.finrank (ResidueField R) (red ((lift (p.val:R))^[i] (sp R W))) = _
  rw [Function.iterate_fixed e,reduction_rank R u]

theorem eventually_exact : ∃ n, ∀ i ≥ n, (meter u J).readAt (inputImage R A S) i =
    Module.finrank ℚ (S.map (linear ℚ A)) := by
  rw [← rank_image R p u]
  exact terminal u _

theorem estimate (n : ℕ) :
    (↑((n+1) * (Module.finrank ℚ (S.map (linear ℚ A)) -
      (meter u J).readAt (inputImage R A S) n)) : ℕ∞) ≤ rel (upper R A S) (inputImage R A S) := by
  have t (i : ℕ) : (meter u J).readAt (upper R A S) i = Module.finrank R (upper R A S) := by
    rw [upper,stationary,sp_rank]
  have b := loss_bound u (inputImage R A S) (upper R A S) (image_inclusion R S A) t n
  rw [upper,sp_rank] at b
  exact b

theorem weight_stage {n : ℕ} (a : 1 ≤ n) :
    rel (sp R (span ℚ (Tensor.total n))) (span R (Tensor.total n)) =
      ↑(Tensor.chargeAt n p) := by
  classical
  rw [local_length R p u (Tensor.ambient_smith a),sum_exponents,Tensor.chargeAt,Tensor.indexAt,
    (Tensor.ambient_smith a).1.index]

end SmithLayers.Local
