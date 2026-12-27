-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.Restrict
public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.ColInl
import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.SubgroupIffMatrix
import ArithmeticFoundation.DyadicCycleBound.ParameterChoices.PowBound

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

def cBoxValuations (C K L v u : ℕ) : AddBoxData :=
  ⟨3 * L, C * K * L * v * logLeNatAbs u, C * K * L * v * logLeNatAbs u, 0, C * L * v⟩

def SecNilIsNilpotentSecData (x C C' : ℕ) : Prop := ∀ (V : Val) (frameInProof : Frame) (T h i₀ i₁ v₀ K n : ℕ), FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v₀ ≤ v →
    C' * v ≤ 2 ^ T → HFCondition frameInProof T h i (cBoxValuations C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem maximal_ideal_identity {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : ValFrameConditionRestrict x c c₂ C) :
    ∃ C', SecNilIsNilpotentSecData x C C' := by
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  refine ⟨(8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : (8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48 = C'
  intro V frameInProof T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW hvImpl hv₀ hT
  obtain ⟨hF, -, power_series, -, -, K0, -⟩ := id E
  have hx : 64 * c ≤ x :=
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h1 7))
      _ ≤ x := by rwa [← pow_succ]
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  rw [← hS] at hw
  have log_bound : ∀ a ≤ C', a * S ≤ w := fun a ha => (Nat.mul_le_mul ha (Nat.le_self_pow (by norm_num) S)).trans hw
  have sublatticeSub : C ≤ C * S := Nat.le_mul_of_pos_right _ (by omega)
  have tags : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w :=
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left (by rw [add_mul, mul_assoc]; omega) 5
      _ ≤ C' * S ^ 5 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw
  have addr : C * (k + 2 * C + 5 + 6) ≤ w :=
    calc _ ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by rw [add_mul, mul_assoc]; omega)
      _ ≤ w := by rw [← mul_assoc]; exact log_bound _ (by omega)
  have many : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) hvImpl
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = K * v * logLeNatAbs (x ^ L * w) := ⟨_, rfl⟩
  have valuationLePowBoxValuations : v ≤ y := hy ▸ (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (ClogLePowClogTheory.value_pos_frame _))
  have all := ClogLePowClogTheory.subgroup_iff_matrix (M := A * y) H E hx (by omega) (by omega) ((Nat.le_self_pow two_ne_zero c₂).trans h3)
    ((Nat.mul_le_mul_right _ (by omega)).trans hv₀) ((Nat.mul_le_mul_right _ (by omega)).trans hT)
    (B := k + 2 * C + 5) (by omega) (Nat.le_add_left _ τ) tags addr hn
    ((Nat.mul_le_mul_left _ (by omega)).trans (log_bound 48 (by omega))) many
    (hy ▸ Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) valuationLePowBoxValuations) L i W N k τ hi hi' hN
    (by have := Nat.lt_pow_succ_log_self one_lt_two k; rw [hL]; omega) (by omega) (by omega) le_rfl hW
  have dimInProof : (L + 1) * (A * y) ≤ C' * K * L * v * logLeNatAbs (x ^ L * w) :=
    calc (L + 1) * (A * y) ≤ 2 * L * (A * y) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * A * (L * y) := by ring
      _ ≤ C' * (L * y) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [hy]; ring
  exact ClogLePowClogTheory.frame_in_proof_hf_condition all ⟨le_rfl, dimInProof, dimInProof, le_rfl, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))⟩
    (hF.intermediate_field_gt hi (by omega) hi')

def ValFrameConditionBoxValuations (x C C' : ℕ) : Prop := ∀ (V : Val) (frameInProof : Frame) (T h i₀ i₁ v₀ K n : ℕ), FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    XB frameInProof T h i (cBoxValuations C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem exists_c {x C C' : ℕ} (h1 : 2 ≤ x) (H : SecNilIsNilpotentSecData x C C') : ∃ C'', ValFrameConditionBoxValuations x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hC'' : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = C''
  intro V frameInProof T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu hN hvImpl hv₀ hT
  obtain ⟨hF, -, power_series, n0, tNotMem, K0, -⟩ := id E
  have finrankEqSubmodule : ∀ e ≤ C'', (τ + T) ^ e ≤ u := fun e he => (Nat.pow_le_pow_right (by omega) he).trans hu
  have u0 : 0 < u := finrankEqSubmodule 0 (by omega)
  have ArithmeticSubmoduleMatrixCarrier : v / u * u ≤ v := Nat.div_mul_le_self v u
  have ValuationSubringRelativeInequality : v / u ≤ v := Nat.div_le_self v u
  have small : ∀ a ≤ C'', a * v ≤ 2 ^ T := fun a ha => (Nat.mul_le_mul_right _ ha).trans hT
  have factorialBound : ∀ e ≤ 3 * T / 4 + C'', 2 ^ e * u ≤ v := fun e he =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos he)).trans hvImpl
  obtain ⟨W, k, hk, hW, red⟩ := ClogLePowClogTheory.exists_frame_flat (V := V) (frameInProof := frameInProof) (h := h) (i := i) power_series
    ((Nat.le_div_iff_mul_le u0).2 hN) ((Nat.le_div_iff_mul_le u0).2 (factorialBound _ (by omega)))
    (by have := small 16 (by omega); omega) (finrankEqSubmodule 12 (by omega)) ArithmeticSubmoduleMatrixCarrier (by have := small 1 (by omega); omega)
  have hL' : Nat.log 2 k + 1 ≤ L := hL ▸ Nat.succ_le_succ (Nat.log_mono_right (by omega))
  obtain ⟨w, w1Impl, w2_impl, submoduleExpSym, submoduleBoxValuations⟩ := ClogLePowClogTheory.pow_bound_in_proof_pow_bound (x := x) (C := C') (u := u) (by omega) (by omega) n0 tNotMem (hL ▸ hL')
    ((Nat.pow_le_pow_left (Nat.le_add_left T τ) _).trans (finrankEqSubmodule _ (by omega)))
  generalize hl : Nat.log 2 k + 1 = l at hL' w2_impl submoduleExpSym
  have inner := H V frameInProof T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl.symm le_rfl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)).trans submoduleBoxValuations) w1Impl
    (calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul hW submoduleExpSym
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := by omega)
    (calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ k * (2 * u) := Nat.mul_le_mul_left _ submoduleExpSym
      _ = 2 ^ (T / 2 + C' + k + 1) * u := by ring
      _ ≤ v := factorialBound _ (by omega)
      _ ≤ 49152 * v := by omega)
    (((Nat.mul_le_mul_right _ (by omega)).trans hv₀).trans (by omega))
    (by rw [← mul_assoc]; exact small _ (by omega))
  have out := red _ (hF.intermediate_field_gt hi (by omega) (show i + 3 * l ≤ i₁ by omega)) (ClogLePowClogTheory.frame_in_proof_frame inner le_rfl le_rfl le_rfl w2_impl)
  have valuationLePowBoxValuations : v ≤ K * L * v * logLeNatAbs u :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos K0 (by omega))).trans (Nat.le_mul_of_pos_right _ (ClogLePowClogTheory.value_pos_frame u))
  have dimInProof : C' * K * l * (49152 * v) * logLeNatAbs (x ^ l * w) + 10 ^ 19 * v ≤ C'' * K * L * v * logLeNatAbs u + 0 :=
    calc C' * K * l * (49152 * v) * logLeNatAbs (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * logLeNatAbs u) + 10 ^ 19 * (K * L * v * logLeNatAbs u) := by
          gcongr; exact (ClogLePowClogTheory.pow_le_pow_left_succ_le_succ_le submoduleExpSym).trans (ClogLePowClogTheory.mul_bound_in_proof_frame u)
      _ = (393216 * C' + 10 ^ 19) * (K * L * v * logLeNatAbs u) := by ring
      _ ≤ C'' * (K * L * v * logLeNatAbs u) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine ClogLePowClogTheory.frame_in_proof_parameter_choices out ⟨?_, dimInProof, dimInProof, le_rfl, ?_⟩ (hF.intermediate_field_gt hi (by omega) hi')
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  · calc C' * l * (49152 * v) + 0 = 49152 * C' * l * v := by ring
      _ ≤ C'' * L * v := by gcongr; omega

end
end ArithmeticProofFramework.DyadicCycleBound
