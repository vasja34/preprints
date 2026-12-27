-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.DyadicFourCycleTable
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ExistsTopGt
public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.LoadPos
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ProtectedIntegral
import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.Table
import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.PiFinsetUniv
import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.ElimCard

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace GridTensorNetworks

def ElimExpCondition (u J : ℕ) (D : (WeierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (WeierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    IsRationalTensorRestriction (R j) (logIdentity loadInProof fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem sub_le_rexp (h : ¬ DyadicCycleLowerBound) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (WeierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧ (J : ℝ) ≤ 2 ^ (δ * u) ∧
      ElimExpCondition u J (L 0) ∧ ArithmeticCondition L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  have logHeightLeFinrank : ∀ᶠ u : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * u) ∧ HasDyadicCycleApproximation u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u)) := by
    by_contra hc
    refine h (FilterAtTopConditionDyadicFourCycleTable.and_eventually_filter ⟨δ, C₀ + 5, hδ.1, (not_eventually.1 hc).mono fun u hu J hJImpl hI => ?_⟩)
    exact hu ⟨J, hJImpl, hI⟩
  filter_upwards [logHeightLeFinrank, eventually_ge_atTop 2]
  rintro u ⟨J, hJImpl, hI⟩ hu
  have hJ' : (J : ℝ) ≤ 2 ^ u := by
    rw [← Real.rpow_natCast]
    exact hJImpl.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2))
  obtain ⟨L, t, hL, hsplit⟩ := table_identity hu hJ' hI
  rcases J.eq_zero_or_pos with rfl | hJ0Impl
  ·
    refine ⟨L, 1, one_pos, ?_, ⟨fun _ => 0, by simpa using hL, fun _ => ⟨0, u.zero_le, LogIdentityCondition.aeval_iff.finrank_bound⟩⟩, hsplit⟩
    exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg)
  · exact ⟨L, J, hJ0Impl, hJImpl, ⟨_, hL, fun j => ⟨_, (t j).hp, (IsRationalTensorRestriction.smul _ _).trans (table_gt (t j)).finrank_bound⟩⟩, hsplit⟩

private theorem smul_smul_mul_comm {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (WeierstrassCurveSubmodule → Q) → ℚ) :
    MaxCondition ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using MaxCondition.apply_ite_cast c ((a : ℚ) • T)

theorem log_identity_identity {u J : ℕ} (hJImpl : 0 < J) (L : Fin 3 → (WeierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ) (hL : ElimExpCondition u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (WeierstrassCurveSubmodule → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        expIntegral L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ MaxConditionCondition (H ^ k) (R P) (logIdentity loadInProof fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R, hR, hres⟩ := hL
  choose p hp hres using hres
  choose a ha hres using fun j => (hres j).exists_card_pos_card.choose_spec.imp fun _ h => And.intro h.1 h.2.2
  choose b hb hint using fun c => c_ne_nat_abs (L c)
  set q := (∏ j, a j) * ∏ c, b c with hq
  have hq0Impl : 0 < q := Nat.mul_pos (prod_pos fun j _ => ha j) (prod_pos fun c _ => hb c)
  have hq1Impl : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq0Impl
  have hL' : ∀ c, Integral (((q : ℚ) • L) c) := fun c =>
    (smul_smul_mul_comm ((dvd_prod_of_mem b (mem_univ c)).mul_left _) _).valuation_le_mul (hint c)
  have hR' : ∀ j, LogIdentityCondition loadInProof (((q : ℚ) • R) j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e := fun j =>
    (smul_smul_mul_comm ((dvd_prod_of_mem a (mem_univ j)).mul_right _) _).trans (hres j)
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(zMemRange L R c o z : ℝ)| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, by linarith, fun k τ hτ => ⟨fun P => ∑ ν, if ∑ i, (ν i).elim 0 p = P.1 then localResolutionDataNeZero L R τ ν else 0,
    fun P e => _, ?_, fun P => ⟨fun _ => ?_, ⟨q ^ k, pow_pos hq0Impl k, ?_, ?_⟩, ?_, infinite_place_le_c hJImpl hτ P⟩⟩⟩
  · rw [exp_integral_eq_sum hR, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    have : ∑ i, (ν i).elim 0 p ≤ u * k := by
      refine (sum_le_card_nsmul _ _ u fun i _ => ?_).trans_eq (by simp [mul_comm])
      cases ν i <;> simp [hp]
    rw [Fintype.sum_eq_single (⟨_, Nat.lt_succ_of_le this⟩ : Fin (u * k + 1)), ite_eq_left rfl]
    exact fun P hP => ite_eq_right fun h => hP (Fin.ext h.symm)
  · positivity
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  · simpa [pow_identity_pi_finset_univ, smul_sum] using elim_eq_min (k := k) (Fintype.card_fin _) hL' hp hR' τ P
  · refine le_trans ?_ ((sum_bound_pi_finset_univ τ).trans (pow_le_pow_left₀ hB0 (by linarith) k))
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    simp only [Finset.sum_apply, Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => ?_)
    split_ifs <;> simp

theorem push_log_identity {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ] [DecidableEq Λ]
    (R : LamDenseIsDenseLamData g → (WeierstrassCurveSubmodule → Q) → ℚ) (sz : LamDenseIsDenseLamData g → Fin 4 → ℕ) (heightLeFinrank : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, MaxConditionCondition H (R s) (logIdentity loadInProof fun i => Fin (sz s i))) (π : MeasureProdCondition g → Λ) (hm : MvPolynomialMatrix g → Λ) :
    MaxConditionCondition (H ^ g ^ 2) (push hm (algebraMapIdentitySumProductFormulas R))
      (logIdentity (E := LamDenseIsDenseLamData g × Fin 4 ⊕ MvPolynomialMatrix g)
        (Sum.elim (fun w b => π (succCastSucc w.1 (loadInProof w.2 b))) fun e b => cond b (hm e) (π (lastInProof e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q hq hMvPolynomialDivisibility hR using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => hq s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    exact (prod_le_prod₀ (fun s _ => (q s).cast_nonneg) fun s _ => hMvPolynomialDivisibility s).trans_eq (by simp)
  · have := push_log_identity_elim_card loadInProof _ sz heightLeFinrank hR π hm
    rw [prod_identity_elim_card] at this
    rw [Nat.cast_prod]
    exact this

end GridTensorNetworks

end ArithmeticProofFramework
