-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.TargetPush

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

namespace IntegralPushTheory

def PolynomialTargetCondition (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ) (τ : GeneratorsCondition (2 * m * h) k)
    (μ : LamDenseIsDenseLamData (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : TensorValuation (TendstoFinsetSumCondition m)) (σ : ℝ), DistBoundDistCondition F.d →
    (∀ α, F.val (labelledTensor (L 0) (target α)) ≤ σ) →
    F.val (labelledTensor (elimEqMatrix L τ) fun e => elimCenterInvariant (existsTop e)) + h * k * q * Real.log (Fintype.card Q) * distBoundCutAndInteriorCoordinates F.d ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev BoundedGenerators (g k : ℕ) := {p : GeneratorsCondition g k × (LamDenseIsDenseLamData g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def rangeIffComap {g k : ℕ} (p : BoundedGenerators g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem card_eq_pow_hgauge (g : ℕ) : Fintype.card (LamDenseIsDenseLamData g) = g ^ 2 := by simp

theorem pow_bound_in_proof_hgauge {g k : ℕ} (p : BoundedGenerators g k) : rangeIffComap p ≤ k * g ^ 2 := by
  have : rangeIffComap p ≤ ∑ _s : LamDenseIsDenseLamData g, k := sum_le_sum fun s _ => Nat.lt_succ_iff.1 (p.1.2 s).2
  rwa [sum_const, card_univ, card_eq_pow_hgauge, smul_eq_mul, mul_comm] at this

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def pushExistsTop (q : ℕ) (B : (MvPolynomialMatrix (2 * m * h) → Fin k → Q) → ℚ) :
    (TendstoFinsetSumCondition m → (MvPolynomialMatrix (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  tensorKroneckerProduct (push (fun e => elimCenterInvariant (existsTop e)) B) (wittVectorMeasuredSystems m (Fin (h * k * q) → Q))

noncomputable def hgaugeInProof (ε : ℝ) (q : ℕ) (p : BoundedGenerators (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - rangeIffComap p) * 4 / (2 * m * h : ℕ) + (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem value_nonneg_hgauge (hε : 0 ≤ ε) (p : BoundedGenerators (2 * m * h) k) : 0 ≤ hgaugeInProof ε q p := by
  have : (0 : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 - rangeIffComap p := sub_nonneg.2 (by exact_mod_cast pow_bound_in_proof_hgauge p)
  unfold hgaugeInProof
  positivity

theorem polynomial_bound_hgauge [Nonempty Q] (F : TensorValuation (TendstoFinsetSumCondition m)) (B : (MvPolynomialMatrix (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (labelledTensor (pushExistsTop q B) id) ≤
      F.val (labelledTensor B fun e => elimCenterInvariant (existsTop e)) + h * k * q * Real.log (Fintype.card Q) * distBoundCutAndInteriorCoordinates F.d := by
  refine (F.mul_le_max _ _ _).trans (add_le_add (le_of_eq (F.push' _ _ _)) (le_of_eq ?_))
  rw [polynomial_eq_log_target_push]
  simp [mul_comm]

theorem log_bound_hgauge {g : ℕ} (μ : LamDenseIsDenseLamData g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  have : ∑ s, Real.log (k.choose (μ s)) ≤ ∑ _s : LamDenseIsDenseLamData g, k * Real.log 2 := sum_le_sum fun s _ => by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s)) (by exact_mod_cast Nat.choose_le_two_pow ..)
  rwa [sum_const, card_univ, card_eq_pow_hgauge, nsmul_eq_mul, Nat.cast_pow] at this

theorem polynomial_le_log_hgauge [Nonempty Q] (hb : PolynomialTargetCondition ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ) (p : BoundedGenerators (2 * m * h) k)
    (F : TensorValuation (TendstoFinsetSumCondition m)) (σ : ℝ) (hF : DistBoundDistCondition F.d) (hσ : ∀ α, F.val (labelledTensor (L 0) (target α)) ≤ σ) :
    F.val (labelledTensor (pushExistsTop q (elimEqMatrix L p.1.1)) id) ≤
      rangeIffComap p / (2 * m * h : ℕ) * σ + hgaugeInProof ε q p * Real.log (Fintype.card Q) := by
  refine (polynomial_bound_hgauge F _).trans ((hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ).trans ?_)
  have submoduleZModCutAndInteriorCoordinatesLe := log_bound_hgauge (fun s => (p.1.2 s : ℕ)) fun s => Nat.lt_succ_iff.1 (p.1.2 s).2
  rw [← Nat.cast_sum, ← rangeIffComap, hgaugeInProof]
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := by positivity
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  generalize Real.log (Fintype.card Q) = u at *
  generalize ∑ s, Real.log (k.choose (p.1.2 s)) = names at *
  have h1 : names / g ≤ ε * k * g * u := by
    rw [div_le_iff₀ hg]
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ g ^ 2 * k)
    nlinarith
  have h2 : (rangeIffComap p * σ + (k * g ^ 2 - rangeIffComap p) * (4 * u) + 4 * names) / g =
      rangeIffComap p / g * σ + (k * g ^ 2 - rangeIffComap p) * 4 / g * u + 4 * (names / g) := by ring
  rw [h2]
  nlinarith

theorem log_bound_icc_max_data [Nonempty Q] (hb : PolynomialTargetCondition ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ) {D : (WeierstrassCurveSubmodule → Q) → ℚ}
    (hD : ∀ (F : TensorValuation (TendstoFinsetSumCondition m)) y, F.val (labelledTensor (L 0) y) ≤ F.val (labelledTensor D y)) (p : BoundedGenerators (2 * m * h) k)
    (F : TensorValuation (TendstoFinsetSumCondition m)) :
    F.val (labelledTensor (pushExistsTop q (elimEqMatrix L p.1.1)) id) ≤ rangeIffComap p / (2 * m * h : ℕ) * F.val (labelledTensor (framePre m D) id) +
      hgaugeInProof ε q p * F.val (labelledTensor (expLen (liouvilleLiouvilleFlats m) distTargetPush (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs, hd, hgauge⟩ := F.gen_eq_algebra_map (dist_pos_target_push hm)
  have hu0 : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  have hc := value_nonneg_hgauge (q := q) hε p
  have hMulLeMulOfNonnegLeftIdentityHgauge := mul_le_mul_of_nonneg_left (hgauge _ hu0) hc
  have key : ∀ s', s < s' → F.val (labelledTensor (pushExistsTop q (elimEqMatrix L p.1.1)) id) ≤
      rangeIffComap p / (2 * m * h : ℕ) * F.val (labelledTensor (framePre m D) id) + hgaugeInProof ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs.trans_lt hs'
    have hF := eval_iff_inv_nonneg F h0 fun e he =>
      (hd e he).trans (mul_le_mul_of_nonneg_right hs'.le (dist_pos_target_push hm e he).le)
    have := polynomial_le_log_hgauge hb hm hh hu L p _ _ hF fun α => (hD _ _).trans (polynomial_bound_target_push _ D α)
    rw [TensorValuation.eval_iff_eq_mul_comap_submodule, TensorValuation.eval_iff_eq_mul_comap_submodule, inv_mul_le_iff₀ h0] at this
    refine this.trans_eq ?_
    field_simp
  have hlim : Tendsto (fun s' => rangeIffComap p / (2 * m * h : ℕ) * F.val (labelledTensor (framePre m D) id) +
      hgaugeInProof ε q p * Real.log (Fintype.card Q) * s') (𝓝[>] s) (𝓝 (rangeIffComap p / (2 * m * h : ℕ) *
        F.val (labelledTensor (framePre m D) id) + hgaugeInProof ε q p * Real.log (Fintype.card Q) * s)) :=
    (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)).trans ?_
  linarith

end IntegralPushTheory

end ArithmeticProofFramework
