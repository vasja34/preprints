module

public import SmithLayers.Index

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

variable {B E : Type} [Fintype B]

def rational (x : B → ℤ) : B → ℚ := fun i => x i

theorem clear (x : B → ℚ) : ∃ n : ℕ, n ≠ 0 ∧ ∃ z : B → ℤ, rational z = (n : ℚ) • x := by
  let n := ∏ b, (x b).den
  have a : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => (x b).den_ne_zero
  have e (b : B) : ∃ z : ℤ, (z : ℚ) = (n : ℚ) * x b := by
    obtain ⟨k,h⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ b)
    refine ⟨↑k * (x b).num, ?_⟩
    rw [show n = _ from h,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm _ (k : ℚ),
      mul_assoc,Rat.den_mul_eq_num]
  choose z hz using e
  exact ⟨n,a,z,funext hz⟩

theorem rational_action (M : Matrix E B ℤ) (x : B → ℤ) :
    (intMatrixCast ℚ M).mulVec (rational x) = rational (M.mulVec x) := by
  funext e
  simp [Matrix.mulVec,dotProduct,intMatrixCast,rational]

omit [Fintype B] in
theorem rational_zsmul (x : B → ℤ) (n : ℤ) : rational (n • x) = (n : ℚ) • rational x := by
  funext i
  simp [rational]

theorem in_saturation (M : Matrix E B ℤ) (y : E → ℤ) :
    y ∈ saturation (columns M) ↔
      rational y ∈ Submodule.span ℚ (Set.range (intMatrixCast ℚ M).col) := by
  rw [sat_iff, ← Matrix.range_mulVecLin]
  change (∃ n : ℤ, n ≠ 0 ∧ ∃ x, M.mulVec x = n • y) ↔
      ∃ x, (intMatrixCast ℚ M).mulVec x = rational y
  constructor
  · rintro ⟨n,nz,x,e⟩
    refine ⟨(n : ℚ)⁻¹ • rational x,?_⟩
    rw [Matrix.mulVec_smul,rational_action,e,rational_zsmul,
      inv_smul_smul₀ (Int.cast_ne_zero.mpr nz)]
  rintro ⟨x,e⟩
  obtain ⟨n,nz,z,t⟩ := clear x
  refine ⟨n,Int.natCast_ne_zero.mpr nz,z,?_⟩
  have a : rational (M.mulVec z) = rational ((n : ℤ) • y) := by
    rw [← rational_action,t,Matrix.mulVec_smul,e,rational_zsmul, Int.cast_natCast]
  exact funext fun i => Int.cast_injective (α := ℚ) (congrFun a i)

theorem volume_all (q : B → ℤ) :
    volume q = ∏ i, if q i = 0 then 1 else (q i).natAbs := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => q i ≠ 0)]
  have z (i : {i // ¬q i ≠ 0}) : q i.val = 0 := not_not.mp i.property
  simp only [z, ↓reduceIte,Finset.prod_const_one,mul_one,volume]
  exact Finset.prod_congr rfl fun i _ => (ite_eq_right i.property).symm

theorem pad_volume (P U : Type) [Fintype P] [Fintype U] (q : B → ℤ) :
    volume (padded P U q) = volume q := by
  rw [volume_all, volume_all]
  simp [Fintype.prod_sum_type,padded]
  rfl

omit [Fintype B] in
theorem pad_ordered (P U : Type) {q : B → ℤ} (h : OrderedFactors q) :
    OrderedFactors (padded P U q) := by
  constructor
  · rintro (i|i|i) <;> simp [padded,h.1]
  rintro (i|i|i) (j|j|j) <;> simp [padded,h.2]

end SmithLayers.Integral
