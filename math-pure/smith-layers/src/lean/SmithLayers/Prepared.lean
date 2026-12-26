module

public import SmithLayers.DvrLoop
public import SmithLayers.Stopping

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework IsLocalRing SmithLayers.Integral SmithLayers.Measure
open scoped Pointwise
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
 (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
 (p : Nat.Primes) (u : Irreducible (p.val : R))

variable (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ)) (W : Submodule ℚ (J → ℚ))
  [DecidableEq J] [DecidableEq I]

def prepared := solve W S (mulId J (p.val:ℤ)) A

omit [IsDiscreteValuationRing R] in
theorem projected_eq [CharZero R] :
    inputImage R (snd J I) (prepared p A S W) =
      sp R S ⊓ ( (p.val:R) • sp R W ).comap (linear R A) := by
  rw [inputImage,prepared,projected,Presentation.disk,Submodule.pointwise_smul_def]

omit [DecidableEq J] [DecidableEq I] in
theorem rational_identity (T : Submodule ℚ (I → ℚ)) :
    sp ℚ T = T := on_rational T

theorem original (a : S.map (linear ℚ A) ≤ W) :
    (prepared p A S W).map (linear ℚ (snd J I)) = S := by
  have e := projected_eq ℚ p A S W
  rw [inputImage,rational_identity,rational_identity,rational_identity] at e
  rw [e]
  apply inf_eq_left.mpr
  rw [← Submodule.map_le_iff_le_comap]
  refine a.trans ?_
  intro x t
  have b : (p.val:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨(p.val:ℚ)⁻¹ • x,W.smul_mem _ t,smul_inv_smul₀ b x⟩

include u

theorem prepared_kernel [CharZero R] (a : S.map (linear ℚ A) ≤ W) :
    residueImage R (snd J I) (prepared p A S W) =
      red (sp R S) ⊓ LinearMap.ker (linear (ResidueField R) A) := by
  have e (x : I → R) (t : x ∈ sp R S) :
      reduction R I x ∈ LinearMap.ker (linear (ResidueField R) A) ↔
      linear R A x ∈ (p.val:R) • sp R W := by
    have c := sp_pure R W u.ne_zero 1
    rw [pow_one] at c
    rw [← c, Submodule.mem_inf,and_iff_right
      (show linear R A x ∈ sp R W from included R A S W a ⟨x,t,rfl⟩),← kernel u,
      LinearMap.mem_ker,LinearMap.mem_ker]
    exact (congrArg (· = 0) (natural R (residue R) A x)).to_iff
  rw [red_image,projected_eq]
  ext z
  constructor
  · rintro ⟨x,⟨t,b⟩,rfl⟩
    exact ⟨⟨x,t,rfl⟩,(e x t).mpr b⟩
  rintro ⟨⟨x,t,rfl⟩,b⟩
  exact ⟨x,⟨t,(e x t).mp b⟩,rfl⟩

end SmithLayers.Local
