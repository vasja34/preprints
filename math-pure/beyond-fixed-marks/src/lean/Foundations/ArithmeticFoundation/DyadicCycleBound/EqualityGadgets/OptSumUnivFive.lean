-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable {D IsSymmSubCondition : Type} [Fintype D] [Fintype IsSymmSubCondition]

def numMemSpan (b : Bool) (p : Fin 5) (g : TwoFamGenSymData D IsSymmSubCondition) : TwoFamGenSymData D IsSymmSubCondition :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma involutive_in_proof_opt_sum_univ_five (b p) : Function.Involutive (numMemSpan (D := D) (IsSymmSubCondition := IsSymmSubCondition) b p) := fun g => by
  cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool := ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev SubmoduleOptSumUnivFive := (ℕ × ℕ) × (Bool → ℕ)
def toAffinePoint (s : ℕ × ℕ) := min s.1 s.2 / 4
def valuationLtOneOptSumUnivFive (b : Bool) (s : SubmoduleOptSumUnivFive) : Fin 5 → ℕ := ![toAffinePoint s.1 * 4, toAffinePoint s.1 * 4, s.2 (!b), s.1.1 - toAffinePoint s.1 * 4, s.1.2 - toAffinePoint s.1 * 4]
def appendEquivInProof (μ : TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive) (b : Bool) (g : TwoFamGenSymData D IsSymmSubCondition) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else valuationLtOneOptSumUnivFive b (μ (numMemSpan b p g)) p : ℕ) : ℝ)
def dimInProof (μ : TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive) (b : Bool) : ℝ := ∑ g, appendEquivInProof μ b g ^ 2
def opt (μ : TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive) : Bool := decide (dimInProof μ true < dimInProof μ false)
lemma mul_le_min (s : ℕ × ℕ) : toAffinePoint s * 4 ≤ min s.1 s.2 := Nat.div_mul_le_self ..
lemma dim_bound_opt_sum_univ_five (μ : TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive) (b : Bool) : dimInProof μ (opt μ) ≤ dimInProof μ b := by
  by_cases h : dimInProof μ true < dimInProof μ false <;> cases b <;> simp only [opt, h, decide_true, decide_false] <;> linarith

lemma elim_bound_opt_sum_univ_five {c J w s : ℝ} (hJImpl : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 + 17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  have h0 : 0 ≤ c := by linarith
  have a1 : (8 * c - J + w + s) ^ 2 ≤ (8 * c + w + s) ^ 2 - 12 * c * J := by
    nlinarith [mul_nonneg hJImpl (by linarith : 0 ≤ 4 * c + 2 * (w + s) - J)]
  have a2 : (3 * c + 5 * J) ^ 2 ≤ 12 * c ^ 2 + 64 * c * J := by
    nlinarith [mul_nonneg hJImpl (sub_nonneg.2 hc), mul_nonneg hJImpl h0]
  have a3 : 2 * (w * s) ≤ (w ^ 2 + s ^ 2) / 2 + 32 := by
    rcases h with h | h <;> nlinarith [sq_nonneg (w - 2 * s), sq_nonneg (s - 2 * w)]
  nlinarith [mul_nonneg h0 hJImpl, mul_nonneg h0 hw, mul_nonneg h0 hs, sq_nonneg w, sq_nonneg s, sq_nonneg c]

lemma dim_le_sum (μ : TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive) : 4 * dimInProof μ true ≤ ∑ g, 17 / 2 * ((valuationLtOneOptSumUnivFive true (μ g) 1 : ℝ) ^ 2 +
    ((valuationLtOneOptSumUnivFive true (μ g) 2 : ℝ) ^ 2 + 16 * (valuationLtOneOptSumUnivFive true (μ g) 3 : ℝ) ^ 2) + 16 * (valuationLtOneOptSumUnivFive true (μ g) 4 : ℝ) ^ 2) := by
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← (involutive_in_proof_opt_sum_univ_five true 2).bijective.sum_comp (fun g => _ + _),
    ← (involutive_in_proof_opt_sum_univ_five true 4).bijective.sum_comp (fun g => _ * _)]
  simp only [← sum_add_distrib, mul_sum, dimInProof, appendEquivInProof]
  refine sum_le_sum fun g _ => ?_
  simp [Fin.sum_univ_five, sd, numMemSpan]
  generalize (valuationLtOneOptSumUnivFive _ _ 1 : ℝ) = x, (valuationLtOneOptSumUnivFive _ _ 2 : ℝ) = y, (valuationLtOneOptSumUnivFive _ _ 3 : ℝ) = u, (valuationLtOneOptSumUnivFive _ _ 4 : ℝ) = v
  nlinarith [sq_nonneg (x - y), sq_nonneg (u - v),
    sq_nonneg (x - 16 * u), sq_nonneg (x - 16 * v), sq_nonneg (y - 16 * u), sq_nonneg (y - 16 * v)]

lemma uniform_bounds_le_card (μ : TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive) (h : ∀ g, ∃ J : ℕ, J ≤ toAffinePoint (μ g).1 ∧ (μ g).2 true + J = 8 * toAffinePoint (μ g).1 ∧
    (μ g).2 false = 3 * toAffinePoint (μ g).1 + 5 * J) : dimInProof μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (TwoFamGenSymData D IsSymmSubCondition) := by
  have h2 : 316 * dimInProof μ false + 4 * dimInProof μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add_right (dim_le_sum μ) _).trans ?_
    rw [dimInProof, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    obtain ⟨J, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := h g
    have hEqSubIffAddEqIdentity : ((μ g).2 true : ℝ) = 8 * toAffinePoint (μ g).1 - J := by rw [eq_sub_iff_add_eq]; exact_mod_cast j2Impl
    have k1Impl := mul_le_min (μ g).1
    have k2Impl : min _ _ < toAffinePoint (μ g).1 * 4 + 4 := Nat.lt_div_mul_add (by omega)
    simp [appendEquivInProof, Fin.sum_univ_five, sd, numMemSpan, valuationLtOneOptSumUnivFive, hEqSubIffAddEqIdentity, hValuationSubringGtPowerSeries]
    generalize toAffinePoint (μ g).1 = c, (μ g).1.1 = a, (μ g).1.2 = b at *
    obtain ⟨w, rfl⟩ : ∃ w, a = c * 4 + w := ⟨a - c * 4, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ w, b = c * 4 + w := ⟨b - c * 4, by omega⟩
    simp only [Nat.add_sub_cancel_left]; push_cast
    linarith [elim_bound_opt_sum_univ_five J.cast_nonneg (Nat.cast_le.2 j1Impl) w.cast_nonneg s.cast_nonneg (by norm_cast; omega)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  have : (0 : ℝ) ≤ card (TwoFamGenSymData D IsSymmSubCondition) := by positivity
  linarith [dim_bound_opt_sum_univ_five μ false, dim_bound_opt_sum_univ_five μ true]

def rowCond (s : SubmoduleOptSumUnivFive) (f : ℕ) : SubmoduleOptSumUnivFive := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma row_cond_bound (μ : TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive) (f : TwoFamGenSymData D IsSymmSubCondition → ℕ) (b g) :
    appendEquivInProof μ b g ≤ appendEquivInProof (fun g => rowCond (μ g) (f g)) b g + 5 * f (numMemSpan b 2 g) := by
  unfold appendEquivInProof
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, valuationLtOneOptSumUnivFive, rowCond] <;> omega
lemma pow_bound_in_proof_opt_sum_univ_five {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have := mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b))
  have e : δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by field_simp; ring
  linarith
lemma dim_le_card {δ : ℝ} (hδ : 0 < δ) (μ : TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive) (f : TwoFamGenSymData D IsSymmSubCondition → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ toAffinePoint (μ g).1 ∧ (μ g).2 true + J = 8 * toAffinePoint (μ g).1 ∧
      (μ g).2 false = 3 * toAffinePoint (μ g).1 + 5 * J + 5 * f g) : dimInProof μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (TwoFamGenSymData D IsSymmSubCondition)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  obtain ⟨μ', hμ'⟩ : ∃ μ' : TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive, μ' = fun g => rowCond (μ g) (f g) := ⟨_, rfl⟩
  have h1 := uniform_bounds_le_card μ' fun g => by
    obtain ⟨J, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := h g
    exact ⟨J, by simpa [hμ', rowCond] using j1Impl, by simpa [hμ', rowCond] using j2Impl, by simp [hμ', rowCond, hValuationSubringGtPowerSeries]⟩
  have h2 : dimInProof μ (opt μ') ≤ (1 + δ) * dimInProof μ' (opt μ') + (1 + δ⁻¹) * (25 * ∑ g, (f g : ℝ) ^ 2) := by
    rw [← (involutive_in_proof_opt_sum_univ_five (opt μ') 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    simp only [dimInProof, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (hμ' ▸ row_cond_bound μ f _ g) 2) ((pow_bound_in_proof_opt_sum_univ_five hδ).trans (le_of_eq (by ring)))
  have h3 : 0 ≤ (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + δ)
  simp only [show ∀ g, (μ' g).1 = (μ g).1 from fun g => by rw [hμ']; rfl] at h4
  linarith [dim_bound_opt_sum_univ_five μ (opt μ')]

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
