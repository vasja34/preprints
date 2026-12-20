-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpaceOffIdentity
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def primrecGtRange (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def AddMonoidAlgebraCondition (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  primrecGtRange vr (fun (_ : G) _ => D) j < H 0 + primrecGtRange vr n j ∧ H 0 + primrecGtRange vr n j ≤ H j + primrecGtRange vr (fun (_ : G) _ => D) j

def expBound (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if AddMonoidAlgebraCondition H D vr n then 2 ^ (primrecGtRange vr (fun (_ : G) _ => D) (.last r) - primrecGtRange vr n (.last r)) else 0

lemma card_bound_add_monoid_algebra_last (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    primrecGtRange vr n j ≤ card G * (card C * m) :=
  sum_le_card_nsmul _ _ _ fun g _ => (sum_le_card_nsmul _ _ m fun c _ => h g c).trans
    (Nat.mul_le_mul_right m (card_le_univ _))

def eeInProof (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : MatrixAddMonoidAlgebraFrame :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma range_eq_add_add_monoid_algebra_last (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), eeInProof h D vr n k = h + primrecGtRange vr n j - primrecGtRange vr (fun (_ : G) _ => D) j := by
  have one : ∀ (i : ℕ) (a : ℤ), ∑ k ∈ range (j + 1), Finsupp.single i a k = if i ≤ j then a else 0 :=
    fun i a => by simp [Finsupp.single_apply]
  simp only [eeInProof, Finsupp.add_apply, sum_add_distrib, Finsupp.finsetSum_apply]
  rw [one, ite_eq_left (Nat.zero_le _), sum_comm, add_sub_assoc]
  congr 1
  simp only [primrecGtRange, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun c _ => by rw [one]; rfl

lemma last_identity_add_monoid_algebra_last (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    supportLeUniv (eeInProof h D vr n) = h + primrecGtRange vr n (.last r) - primrecGtRange vr (fun (_ : G) _ => D) (.last r) := by
  rw [← range_eq_add_add_monoid_algebra_last, supportLeUniv]
  refine Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun _ _ => rfl
  by_contra hk'
  have hk0Impl : r + 1 ≤ k := by simpa using hk'
  have : ∀ c, (vr c : ℕ) ≠ k := fun c => ((vr c).2.trans_le hk0Impl).ne
  have h0 : 0 ≠ k := by omega
  simp [eeInProof, this, h0] at hk

lemma iff_add_monoid_algebra (vr : C → Fin r) (n : G → C → ℕ) : RangeSubmoduleCondition H r (eeInProof (H 0) D vr n) ↔ AddMonoidAlgebraCondition H D vr n := by
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · have := h j j.2
    rw [range_eq_add_add_monoid_algebra_last] at this; omega
  · have := h ⟨j, hj⟩
    have e := range_eq_add_add_monoid_algebra_last (D := D) (H 0) vr n ⟨j, hj⟩
    simp only at this e
    rw [e]; omega

lemma add_monoid_algebra_identity {X : Type} (S : Finset X) (e : X → MatrixAddMonoidAlgebraFrame) (z : X → ℤ) :
    ∏ x ∈ S, (AddMonoidAlgebra.single (e x) (z x) : SubmoduleAddMonoidAlgebraFrame) = AddMonoidAlgebra.single (∑ x ∈ S, e x) (∏ x ∈ S, z x) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, AddMonoidAlgebra.single_mul_single]

lemma finsupp_eq_exp_bound (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * comapBoundZeroLeOneLe H (r + 1) (normEqCastGt (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * expBound H D vr n : ℤ) : ℚ) := by
  simp only [add_monoid_algebra_identity, normEqCastGt, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [comapBoundZeroLeOneLe, coeff_sum_eq_pow]
  change _ * (if RangeSubmoduleCondition H (r + 1) (eeInProof (H 0) D vr n) then _ * (2 : ℚ) ^ (-supportLeUniv (eeInProof (H 0) D vr n)) else 0) = _
  rw [iff_add_monoid_algebra, expBound, last_identity_add_monoid_algebra_last]
  split_ifs with hw
  · have := (hw (.last r)).2
    rw [Fin.val_last, hH] at this
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left this)
    rw [hq, Nat.add_sub_cancel_left, mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [← zpow_natCast]
    congr 2; ring
  · simp

end
end ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpaceOffIdentity
