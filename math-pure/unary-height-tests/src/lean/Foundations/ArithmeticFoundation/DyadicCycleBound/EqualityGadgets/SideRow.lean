-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ImpIntermediateField
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.AevalIff
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ToXAcc

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

def RowSideCondition [Val] (D j : ℕ) (p : AddMonoidAlgebraData) (l s : ℕ) : Prop := ∃ A : IsCompactIsOpenCondition (SubmoduleIdealMvPowerSeries l), SubmoduleElimConditionOrderReductionHypotheses D j p A ∧
  ∀ row st side, SubmoduleBinaryPolynomial s (A row st side) ∧ ∀ a, CoeffSupportCondition j (j + 1) (A row st side a) ∧ idealEqLog D (A row st side a) ≤ 2 ^ (2 * s)
def SubmoduleConditionSideRow [Val] (D j : ℕ) (p : AddMonoidAlgebraData) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : LogHeightCondition (SubmoduleIdealMvPowerSeries l) H G β ld, ElimCardCardCondition D j p fl (· + q) A ∧
  ∀ st v, SubmoduleBinaryPolynomial s (A st v) ∧ ∀ a, CoeffSupportCondition j (j + 1) (A st v a) ∧ idealEqLog D (A st v a) ≤ 2 ^ (2 * s)

theorem side_in_proof [Val] {D j l s : ℕ} {p : AddMonoidAlgebraData} (h : ArithmeticAbelianHeightsValCondition D j p 4 (2 ^ l) s) :
    RowSideCondition D j p l (1000 * (s + 2 ^ l)) := exists_row_side h

def ValEquivCondition {k d : ℕ} (g : Fin d → BinaryVector k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.SrcCompatAevalIffTgtData j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → SubmoduleConditionSideRow D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * logLeNatAbs (2 ^ l)⟩ l
      (K * 2 ^ l * logLeNatAbs (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

set_option maxHeartbeats 260000 in
theorem exists_unfold_add_mul (h : SubmoduleSpanConditionDyadicCycleApproximation) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → BinaryVector k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, ValEquivCondition g β ld K C C' b n φ := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀ + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hν, hβ, hg, hLdNonneg, n₀, b, h⟩ := h ν k₀
  obtain ⟨n₁, h₁⟩ := FailCompTheory.card_le_sqrt_to_x_acc b
  have hK : 0 < FailCompTheory.toXInProof (2 ^ k) d β ld := by unfold FailCompTheory.toXInProof; omega
  refine ⟨k, hk, d, g, β, ld, hd, hν, by omega, by rw [add_mul, add_mul]; omega,
    n₀ + n₁ + 2 * FailCompTheory.toXInProof (2 ^ k) d β ld, b, _, hK, fun C C' n hC hC' hn => ?_⟩
  have h1 : 1 ≤ C' := (Nat.mul_pos hK (by omega)).trans_le hC'
  have h2 : ∀ a ≤ n₀ + n₁ + 2 * FailCompTheory.toXInProof (2 ^ k) d β ld, a * (C + C') ^ 3 ≤ n := fun a ha =>
    (Nat.mul_le_mul_right _ ha).trans hn
  have pb : 0 < β := hd.trans_le hβ
  have hmain := h C C' n hC h1 (h2 _ (by omega))
  letI : Fintype (Fin k → NumberFieldLamCondition) := Pi.instFintype
  have cert := FailCompTheory.submodule_le_pow_to_x_acc (dec := fun π x => Fintype.decidableForallFintype)
    (i2_impl := inferInstance) (i3_impl := inferInstance) (i4_impl := inferInstance) (g := g) (β := β) (ld := ld) (b := b) (n := n) (C := C) (C' := C')
    hd pb hg hmain le_rfl hC hC'
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (h2 _ (by omega))) (h₁ _ n (by omega) (h2 _ (by omega)))
  exact cert

lemma RowSideCondition.mono [Val] {D j l s s' : ℕ} {p p' : AddMonoidAlgebraData} (h : RowSideCondition D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : RowSideCondition D j p' l s' := by
  obtain ⟨A, ⟨ψ, triImpl, hψ⟩, hA⟩ := h
  exact ⟨A, ⟨ψ, fun x => (triImpl x).mono h1 h2 h3 h4, hψ⟩, fun row st side => ⟨submodule_in_proof_arg_comp (hA row st side).1 h0, fun a =>
    ⟨((hA row st side).2 a).1, ((hA row st side).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩
lemma SubmoduleConditionSideRow.mono [Val] {D j l s s' β ld : ℕ} {p p' : AddMonoidAlgebraData} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : SubmoduleConditionSideRow D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : SubmoduleConditionSideRow D j p' l s' fl β ld := fun q => by
  obtain ⟨A, triImpl, hA⟩ := h q
  exact ⟨A, fun x => (triImpl x).mono h1 h2 h3 h4, fun st v => ⟨submodule_in_proof_arg_comp (hA st v).1 h0, fun a =>
    ⟨((hA st v).2 a).1, ((hA st v).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
