-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates
public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.DistNonneg
import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.EvalNeTop

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace GridTensorNetworks

theorem pow_bound_in_proof_dist_le_target {P : Type} (G : IccMaxData P) (z c p : P) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) :
    G.d (G.a_mem_intermediate_field z c t) p ^ 2 ≤ t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
  have hcnImpl := G.dist_bound_power_estimates ht' (G.hIccEqMul z c t ht').1 (G.hIccEqMul z c t ht').2 p
  have hD : |G.d z c - G.d p c| ≤ t := by
    have h₁ := G.add_bound_comap_submodule z p c
    have h₂ := G.add_bound_comap_submodule p z c
    rw [G.or_comm_eq p z] at h₂
    rw [abs_le]
    constructor <;> linarith
  have h₁ : G.d z p ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (G.value_nonneg_comap_submodule z p) hp 2
  have h₂ : (G.d z c - G.d p c) ^ 2 ≤ t ^ 2 := sq_le_sq' (abs_le.1 hD).1 (abs_le.1 hD).2
  rw [G.or_comm_eq c p] at hcnImpl
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h₂ ht.1.le]

private theorem add_bound_dist_le_target {P : Type} (G : IccMaxData P) (z c p : P) {t η ρ : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ) (algebraMapDistLeTarget : ρ ≤ 2) :
    G.d (G.a_mem_intermediate_field z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have hstepImpl := pow_bound_in_proof_dist_le_target G z c p ht hp
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.add_bound_comap_submodule z p c]
  generalize t - (G.d z c - G.d p c) = δ at *
  have ht0Impl := ht.1
  have kInProof : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have h₁ : t ^ 2 * (G.d z c - 1) ^ 2 ≤ (t * ρ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 hρ).1 (abs_le.1 hρ).2) (sq_nonneg t)
  have h₂ : 2 * t * G.d z c * δ ≤ (t * (η / 2) + 3 / η * δ) ^ 2 := by
    have hℓ : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
    have spanUnivLogLePow : 4 * (t * (η / 2) * (3 / η * δ)) = 2 * t * 3 * δ := by field_simp; ring
    have : 2 * t * G.d z c * δ ≤ 2 * t * 3 * δ := by gcongr
    linarith [sq_nonneg (t * (η / 2) - 3 / η * δ)]
  have h₃ : 0 ≤ t * ρ * (t * (η / 2) + 3 / η * δ) := by positivity
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2

private theorem target_le_pow {P : Type} (G : IccMaxData P) {m h : ℕ} {ι : TendstoFinsetSumCondition m → P} {Φ : EuclideanPlane → P} {κ η : ℝ}
    (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : DivNatRevTheory.ElimExpCondition G.toTensorValuation Φ)
    (hι : DivNatRevTheory.CondSuccCondition G.toTensorValuation ι Φ κ) :
    ∑ s : LamDenseIsDenseLamData (2 * m * h), ∑ l, G.d (G.a_mem_intermediate_field (Φ (withLpToLpLabelSpaceGeometry s)) (ι (target (oneLeValuation s) l)) (1 / (2 * m * h : ℕ)))
        (Φ (withLpToLpCutAndInteriorCoordinates (succCastSucc s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := by exact_mod_cast (by positivity : 0 < 2 * m * h)
  have ht : (1 : ℝ) / (2 * m * h : ℕ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg⟩
  have hρ : κ + 2 / m ≤ 2 := by
    have : (2 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hm)
    linarith
  calc _ ≤ ∑ s : LamDenseIsDenseLamData (2 * m * h), ∑ l : WeierstrassCurveSubmodule,
        (1 / (2 * m * h : ℕ) * (κ + 2 / m + η / 2) + 3 / η * DivNatRevTheory.evalNeTop G.toTensorValuation ι Φ s l) :=
        sum_le_sum fun s _ => sum_le_sum fun l _ =>
          add_bound_dist_le_target G _ _ _ ht (hΦ.trans_eq_false_eq_true_le s l) hη (hι.target_abs_sub_le s l) hρ
    _ = 4 * (κ + 2 / m + η / 2) * (2 * m * h : ℕ) +
        3 / η * ∑ s : LamDenseIsDenseLamData (2 * m * h), ∑ l : WeierstrassCurveSubmodule, DivNatRevTheory.evalNeTop G.toTensorValuation ι Φ s l := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
        rw [Nat.cast_pow, add_left_inj]
        generalize ((2 * m * h : ℕ) : ℝ) = g at hg ⊢
        field_simp
        push_cast
        ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hΦ.sum_le_pow_label_space_geometry (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
        linarith

theorem dist_le_target {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : IccMaxData P) (ι : TendstoFinsetSumCondition m → P) (Φ : EuclideanPlane → P),
      (∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : EuclideanPlane, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (withLpToLp p)| ≤ κ) →
      ∑ s : LamDenseIsDenseLamData (2 * m * h), ∑ l, G.d (G.a_mem_intermediate_field (Φ (withLpToLpLabelSpaceGeometry s)) (ι (target (oneLeValuation s) l)) (1 / (2 * m * h : ℕ)))
          (Φ (withLpToLpCutAndInteriorCoordinates (succCastSucc s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : MvPolynomialMatrix (2 * m * h), G.d (Φ (withLpToLpCutAndInteriorCoordinates (lastInProof e))) (ι (elimCenterInvariant (existsTop e))) ≤ ε := by
  have hlim : ∀ᶠ m : ℕ in atTop, (12 + 288 / ε) / (m : ℝ) ≤ ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (half_pos hε)
  filter_upwards [hlim, eventually_ge_atTop 2] with m finsuppSingleRestrict hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast one_le_two.trans hm
  have hκ : (1 : ℝ) / m ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hm1 two_ne_zero)
  have hμ : (1 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 hm1
  have hsplit : (12 + 288 / ε) / (m : ℝ) = 12 * (1 / m) + 288 / ε / m := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (target_le_pow G hm hh (hκ.trans hμ) (by positivity : 0 < ε / 4) hΦ hι).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h₁ : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε / (m : ℝ) := by field_simp; ring
    have h₂ : (2 : ℝ) / m = 2 * (1 / m) := by ring
    linarith
  · have h₁ : 0 ≤ 288 / ε / (m : ℝ) := by positivity
    have h₂ : (0 : ℝ) ≤ 1 / m := by positivity
    linarith [DivNatRevTheory.CondSuccCondition.exists_top_le_add (F := G.toTensorValuation) hι e]

end GridTensorNetworks

end ArithmeticProofFramework
