-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.LogBound
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.InfimumProductIdentity
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.PosNode

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem log_le_add_vleft_identity_le_rfl (C : LiouvilleFlatCertificate) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → EuclideanPlane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {specCommRingCatVleftIdentityLeRfl j h G : ℝ} (hValueNonnegVleftIdentityLeRfl : 0 < specCommRingCatVleftIdentityLeRfl) (hj : 0 ≤ j)
    (hG : Flat.vleft y ≤ G) (hG0Impl : 0 < G) (intermediateFieldAdjoinVleftIdentityLeRfl : SecNilIsNilpotentSecData T y (C.F.val (labelledTensor T y) - specCommRingCatVleftIdentityLeRfl) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → SInfData V) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (labelledTensor (tensorKroneckerProduct T (z ℓ).evalEqSum) y) - rankClosure C.F.toTensorValuation ℓ G (tensorKroneckerProduct T (z ℓ).evalEqSum) y) ≤
      h + j := by
  have _ : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := SInfData.prod_identity_directed_e fun ℓ : S => z ℓ
  obtain ⟨ord, hordImpl, ht⟩ := OrdOrientedTheory.injective_ne_ord t
  have aMemB : OrdOrientedTheory.OrdLogCardCondition (tensorKroneckerProduct T w.evalEqSum) y ord (h + 0) (j + 0)
      {F | C.F.val (labelledTensor (tensorKroneckerProduct T w.evalEqSum) y) - specCommRingCatVleftIdentityLeRfl ≤ F.val (labelledTensor (tensorKroneckerProduct T w.evalEqSum) y)} := by
    refine (OrdOrientedTheory.ord_in_proof_congruence_condition hordImpl ht A hA (fun F hF => intermediateFieldAdjoinVleftIdentityLeRfl F ?_) hh).kronecker_map_eq_trace (OrdOrientedTheory.ord_in_proof_ord_oriented_theory hordImpl w) h0 w.value_ne_zero_s_inf_integral
    rw [Set.mem_ofPred_eq, C.F.mul _ _ y h0 w.value_ne_zero_s_inf_integral, F.mul _ _ y h0 w.value_ne_zero_s_inf_integral, OrdOrientedTheory.polynomial_identity_pos_node F C.F] at hF
    linarith
  rw [add_zero, add_zero] at aMemB
  refine le_trans (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg ℓ))
    (aMemB.log_le_add_pos_node C (hT.kronecker_map_eq_trace w.valuation_le_mul) (value_ne_zero_of_isomorphic h0 w.value_ne_zero_s_inf_integral) hValueNonnegVleftIdentityLeRfl hj hG hG0Impl hS)
  exact OrdOrientedTheory.pos_node_bound (hS ℓ hℓ) ((C.F.vleft_identity y).trans_le hG) hG0Impl hw h0 ⟨ℓ, hℓ⟩

theorem pow_dvd_ideal (C : LiouvilleFlatCertificate) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → EuclideanPlane) {G : ℝ} (hG : Flat.vleft y ≤ G)
    (hG0Impl : 0 < G) : LamInProof C.F.toTensorValuation ℓ G y := by
  intro z
  let one : (V → Unit) → ℚ := equalityTensor univ
  have honeImpl : ∀ x, one x = 1 := fun x => by simp [one, equalityTensor]
  have intermediateFieldAdjoinVleftIdentityLeRfl : SecNilIsNilpotentSecData one y (C.F.val (labelledTensor one y) - 1) (Real.log (univ : Finset Unit).card - 0) := fun F _ => by
    simpa using log_card_maximal_ideal_identity (M := Unit) F univ_nonempty y
  have hA := log_le_add_vleft_identity_le_rfl C (integral_in_proof_of_isomorphic _) (ne_iff_arbitrary _) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _)
    (h := 0) one_pos le_rfl hG hG0Impl intermediateFieldAdjoinVleftIdentityLeRfl (fun a => by simp [equalityTensor]) {ℓ} (by simpa) fun _ => z
  have he : ProtectedCondition (tensorKroneckerProduct one z.evalEqSum) z.evalEqSum :=
    ProtectedCondition.of_isomorphic (fun _ => Equiv.punitProd _) fun x => by simp [tensorKroneckerProduct, honeImpl]
  have hd := OrdOrientedTheory.pos_node_identity hℓ ((C.F.vleft_identity y).trans_le hG) hG0Impl he z.value_ne_zero_s_inf_integral
  rw [sum_singleton, add_zero, ← OrdOrientedTheory.posNodeShift, hd, OrdOrientedTheory.posNodeShift] at hA
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hA (Real.log_pos (by exact_mod_cast hℓ.one_lt)))

theorem log_le_add_padic_tensor_valuations (C : LiouvilleFlatCertificate) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → EuclideanPlane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {specCommRingCatVleftIdentityLeRfl j h G : ℝ} (hValueNonnegVleftIdentityLeRfl : 0 < specCommRingCatVleftIdentityLeRfl) (hj : 0 ≤ j)
    (hG : Flat.vleft y ≤ G) (hG0Impl : 0 < G) (intermediateFieldAdjoinVleftIdentityLeRfl : SecNilIsNilpotentSecData T y (C.F.val (labelledTensor T y) - specCommRingCatVleftIdentityLeRfl) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (labelledTensor T y) - sInfPolynomial C.F.toTensorValuation ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz (ℓ : ℕ) : ∃ z : SInfData V, rankClosure C.F.toTensorValuation ℓ G (tensorKroneckerProduct T z.evalEqSum) y - C.F.val (labelledTensor z.evalEqSum y) <
      sInfPolynomial C.F.toTensorValuation ℓ G T y + ε := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : SInfData V, r = rankClosure C.F.toTensorValuation ℓ G (tensorKroneckerProduct T z.evalEqSum) y - C.F.val (labelledTensor z.evalEqSum y)})
      ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ hε
    exact ⟨z, hz⟩
  choose z hz using hz
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (labelledTensor T y) - sInfPolynomial C.F.toTensorValuation ℓ G T y) ≤ ∑ ℓ ∈ S, (Real.log ℓ *
      (C.F.val (labelledTensor (tensorKroneckerProduct T (z ℓ).evalEqSum) y) - rankClosure C.F.toTensorValuation ℓ G (tensorKroneckerProduct T (z ℓ).evalEqSum) y) + Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [← mul_add, C.F.mul _ _ y h0 (z ℓ).value_ne_zero_s_inf_integral]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith [log_le_add_vleft_identity_le_rfl C hT h0 y t A hA hValueNonnegVleftIdentityLeRfl hj hG hG0Impl intermediateFieldAdjoinVleftIdentityLeRfl hh S hS z]

def _root_.ArithmeticProofFramework.LiouvilleFlatCertificate.vleftIdentityLeRfl (C : LiouvilleFlatCertificate) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → EuclideanPlane)
    (hy : 0 < Flat.vleft y) : GNonnegMonoGNonnegData V :=
  FlatRealization.vleftIdentityLeRfl hℓ (C.F.vleft_identity y).le hy (pow_dvd_ideal C hℓ y le_rfl hy)

end ArithmeticProofFramework.FlatRealization
