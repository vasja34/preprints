module

public import SmithLayers.FullInput
public import SmithLayers.Delay

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework IsLocalRing SmithLayers.Integral SmithLayers.Measure
open scoped Pointwise
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B] [DecidableEq I] [DecidableEq J]
 (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
 (p : Nat.Primes) (u : Irreducible (p.val : R))

def pairRow (p : Nat.Primes) (I : Type) [DecidableEq I] :=
  Matrix.fromCols (1 : Matrix I I ℤ) (mulId I (p.val : ℤ))

def axis (I : Type) [Fintype I] := box (⊥ : Submodule ℚ (I → ℚ)) (⊤ : Submodule ℚ (I → ℚ))

omit [DecidableEq I] in
theorem sp_bot : sp R (⊥ : Submodule ℚ (I → ℚ)) = ⊥ := by
  rw [← Submodule.finrank_eq_zero,sp_rank R,Submodule.finrank_eq_zero]

theorem vertical : inputImage R (pairRow p I) (axis I) = level (p.val : R) 1 := by
  rw [inputImage,pairRow,axis,plus_image,sp_bot,Submodule.map_bot,bot_sup_eq,sp_top,
    Presentation.disk,level,pow_one,Submodule.pointwise_smul_def]

omit [IsDiscreteValuationRing R] [IsDomain R] [CharZero R] in
theorem identity : linear R (1 : Matrix I I ℤ) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [mv,cast_id,Matrix.one_mulVec]
  rfl

omit [IsDiscreteValuationRing R] in
theorem plane : inputImage R (pairRow p I) ⊤ = ⊤ := by
  rw [inputImage,sp_top]
  apply top_unique
  intro x _
  refine ⟨Sum.elim x 0,Submodule.mem_top,?_⟩
  rw [pairRow,side,identity]
  exact (congrArg (x + ·) (map_zero (linear R (mulId I (p.val:ℤ))))).trans (add_zero _)

include u
theorem two_domains :
    Module.finrank ℚ ((axis I).map (linear ℚ (pairRow p I))) = Fintype.card I ∧
    read R (pairRow p I) (axis I) = 0 ∧ read R (pairRow p I) ⊤ = Fintype.card I := by
  refine ⟨?_,?_,?_⟩
  · have a := rank_lift u (level (p.val:R) 1 : Submodule R (I → R))
    rw [next_level,undo u,start,finrank_top,Module.finrank_pi] at a
    rw [← rank_image R p u,vertical,next_level,start,a]
  · apply Nat.cast_injective (R:=ℕ∞)
    rw [← first R u,vertical,self_zero le_rfl,Nat.cast_zero]
  · apply Nat.cast_injective (R:=ℕ∞)
    rw [← first R u,plane,unary_step u]

omit u [CharZero R] in
theorem unit_multiple {π : R} (t : Irreducible π) (v : Rˣ) (b : (p.val:R) = π^2 * v) :
    rel (⊤ : Submodule R (Unit → R)) ((p.val:R) • (⊤ : Submodule R (Unit → R))) = 2 := by
  rw [b,mul_smul]
  have e : (v:R) • (⊤ : Submodule R (Unit → R)) = ⊤ := by
    apply top_unique
    intro x _
    rw [Submodule.pointwise_smul_def]
    refine ⟨(↑v⁻¹ : R) • x, Submodule.mem_top,?_⟩
    change (v:R) • ((↑v⁻¹ : R) • x) = x
    rw [← mul_smul,Units.mul_inv,one_smul]
  rw [e]
  exact (ramified_two R t).1

omit u [IsDiscreteValuationRing R] in
theorem scalar_input (s : ℕ) :
    inputImage R (mulId I ((p.val:ℤ)^s)) ⊤ = level (p.val:R) s := by
  have a : linear R (mulId I ((p.val:ℤ)^s)) =
      DistribSMul.toLinearMap R (I → R) ((p.val:R)^s) := by
    apply LinearMap.ext
    intro x
    rw [mv,cast_scalar_identity,mulId,Matrix.smul_mulVec,Matrix.one_mulVec,Int.cast_pow,Int.cast_natCast]
    rfl
  rw [inputImage,a,sp_top,level,Submodule.pointwise_smul_def]

theorem original_scalar (s i : ℕ) :
    (meter u I).readAt (inputImage R (mulId I ((p.val:ℤ)^s)) ⊤) i =
      if s ≤ i then Fintype.card I else 0 := by rw [scalar_input R p,visible]

omit [CharZero R] in
theorem intrinsic_first :
    let X : Submodule R (Unit → R) := level (p.val:R) 1
    rel X ((p.val:R) • X) = 1 ∧ (meter u Unit).rank X = 0 := by
  intro X
  have a := rank_lift u X
  have b : lift (p.val:R) X = ⊤ := by unfold X; rw [next_level,undo u,start]
  rw [b,finrank_top,Module.finrank_pi,Fintype.card_unit] at a
  constructor
  · simpa only [pow_one,a.symm,mul_one,Nat.cast_one] using intrinsic u X 1
  exact visible (I:=Unit) u 1 0

end SmithLayers.Local
