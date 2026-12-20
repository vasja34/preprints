-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.HKOpt
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.EquivEqCard
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ExistsCardComm
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.CardPos
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ExistsElimCardLam
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.DerivIdealSheafIteratePowLe

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt → AddMonoidAlgebraData → ℕ → Prop}

lemma SubgroupEquivSubmoduleCondition.refl_impl : SubgroupEquivSubmoduleCondition hyp D D 0 1 1 := iff_forall_congr_exists_congr.2 fun c => ⟨c + 1, 0, OrderReductionHypothesesSubmodule.refl_impl c⟩

lemma SubgroupEquivSubmoduleCondition.trans {e e' l l' w w'} (h : SubgroupEquivSubmoduleCondition hyp D D' e l w) (h' : SubgroupEquivSubmoduleCondition hyp D' D'' e' l' w') (hAlgebraMapNeZero : 0 ≤ l) (hl : 0 ≤ l')
    (hw0 : 0 < w) (hw : w ≤ 1) : SubgroupEquivSubmoduleCondition hyp D D'' (e + e') (l' * l) (w' * w) := by
  refine iff_forall_congr_exists_congr.2 fun c => ?_
  obtain ⟨a, f, first⟩ := iff_forall_congr_exists_congr.1 h c
  obtain ⟨b, g, second⟩ := iff_forall_congr_exists_congr.1 h' a
  obtain ⟨m, t, hc⟩ := exists_exists_nat_ge_cast_nonneg hAlgebraMapNeZero hl hw0 a b
  exact ⟨t, g + f, first.trans second hc hAlgebraMapNeZero hw0.le hw⟩

theorem imp_in_proof_d_port (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) : SubgroupEquivSubmoduleCondition hyp D (Σ _ : D, Fin r) 0 2 1 :=
  iff_forall_congr_exists_congr.2 fun c => (exists_card_comm D hr c).imp fun t h => ⟨0, h⟩

theorem card_pos_equality_gadgets (hh : ∀ 𝓕 p j, hyp 𝓕 p j → SubmoduleZModIdentity 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ∧
    SubgroupEquivSubmoduleCondition hyp D D' 1 (1 - (40960 : ℝ)⁻¹) (1 / 2) := by
  obtain ⟨σ, pos, size, move⟩ := card_pos_submodule_z_mod_identity hh D hD
  exact ⟨SubringMvPowerSeries D (Fin σ), inferInstance, pos, size, iff_forall_congr_exists_congr.2 move⟩

theorem elim_card_lam (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ BinaryVector k) {f₁ : G₁ → Equiv.Perm (BinaryVector k)}
    {fl : G → Equiv.Perm (BinaryVector k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → RelativeInequalityAtEquivCondition 𝓕 p j fl β ld)
    (hR : SubmoduleResidueField f₁ (card G) β (ld + 1) lam) : SubgroupEquivSubmoduleCondition hyp D (ElimCard G₁ G) 1 (192 * lam + 24) 1 :=
  iff_forall_congr_exists_congr.2 (exists_elim_card_lam D hk port hh hR)

lemma one_lt_log {e l w} (h : SubgroupEquivSubmoduleCondition hyp D D e l w) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) : ∃ c f, InjInjectivePadicValNatData hyp D c f e := by
  obtain ⟨c, f, move⟩ := iff_forall_congr_exists_congr.1 h 0
  obtain ⟨C, hC⟩ := move.one_lt_log hl hw
  exact ⟨C, f, hC⟩

private lemma card_pos_d_port (hh : ∀ 𝓕 p j, hyp 𝓕 p j → SubmoduleZModIdentity 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      SubgroupEquivSubmoduleCondition hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero => exact ⟨D, inferInstance, hD, (pow_one _).ge, by simpa only [pow_zero] using SubgroupEquivSubmoduleCondition.refl_impl⟩
  | succ j ih =>
    obtain ⟨D', _, pos, size, move⟩ := ih
    obtain ⟨D'', _, pos', logGtDPort, move_eq_step⟩ := card_pos_equality_gadgets hh D' pos
    refine ⟨D'', inferInstance, pos', logGtDPort.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left size 5
    · rw [pow_succ' (1 - _), pow_succ' (1 / 2)]
      exact move.trans move_eq_step (by positivity) (by norm_num) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma mul_le_pow_d_port {e p k g d : ℕ} (he : 2 ≤ e) (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) : 2 * d ≤ 2 ^ k := by
  have root := Nat.le_sqrt'.2 hk
  have exponent : (e * 6 + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    nlinarith [Nat.mul_le_mul_right k.sqrt root, Nat.mul_le_mul_left (2 * (6 * e + 2) * p) (by omega : 1 ≤ k.sqrt)]
  have base : e * 6 * 4 ^ (k.sqrt + 1) ≤ 2 ^ (e * 6 + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2, pow_mul 2 2]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have equiv_gt : (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) ≤ 2 ^ k :=
    (Nat.pow_le_pow_left base _).trans (by rw [← pow_mul]; exact sub_in_proof_enc_le_add_left exponent)
  refine (Nat.mul_le_mul_right _ he).trans (hd.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_))
  calc ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 = (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) * g ^ (2 * p) := by
        rw [← pow_mul, mul_comm p, ← mul_pow, mul_assoc, mul_assoc]
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul equiv_gt hg
    _ = (2 ^ k) ^ 2 := (sq _).symm

private lemma p_eq_inl {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧ Nonempty ((Σ _ : D, Fin r) × Bool ↪ BinaryVector k) := by
  have pos := Nat.div_pos hk (by omega)
  have low := Nat.mul_div_le (2 ^ k) (2 * card D)
  have high := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 2 * card D)
  generalize 2 ^ k / (2 * card D) = r at pos low high
  have hCardIdentityExistsCardComm : card (Σ _ : D, Fin r) = card D * r := by simp
  have hCardEqPowExistsElimCardLam : card (BinaryVector k) = 2 ^ k := by simp
  refine ⟨r, pos, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rw [hCardIdentityExistsCardComm]
    nlinarith
  · rw [Fintype.card_prod, hCardIdentityExistsCardComm, hCardEqPowExistsElimCardLam, Fintype.card_bool]
    linarith

theorem inl_strict_bound (hC : LamEquivCondition) : EquivPermConditionOrderReductionHypotheses := by
  intro C
  obtain ⟨lam, hC⟩ := hC C
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (16 * (192 * lam + 24)))
    (by norm_num : 1 - (40960 : ℝ)⁻¹ < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    linarith [lam.cast_nonneg (α := ℝ)]
  have mulMemOfReal : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hj0
  refine ⟨2 * 5 ^ j, (2 + 2 * (6 * 40960 + 2) * 5 ^ j + 4 * 5 ^ j) ^ 2, fun k hk G _ fl β ld hG hEBoundDPort hβ hLdNonneg => ?_⟩
  obtain ⟨f₁, equiv_gt⟩ := hC k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ hLdNonneg
  have : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty G := Fintype.card_pos_iff.1 hG
  have hCardEqSqrt : card (ElimCard (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [card_identity_exists_elim_card_lam, Fintype.card_fin]
    ring
  have hSqrtIdentityDPort : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D, _, pos, size, stars⟩ := card_pos_d_port (hyp := fun 𝓕 p j => SubmoduleZModIdentity 𝓕 p j ∧ RelativeInequalityAtEquivCondition 𝓕 p j fl β ld)
    (fun _ _ _ => And.left) (ElimCard (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) j
  obtain ⟨r, hr, fill, ⟨port⟩⟩ := p_eq_inl pos (mul_le_pow_d_port (by norm_num) hk hEBoundDPort (hCardEqSqrt ▸ size))
  have round := (stars.trans (imp_in_proof_d_port D hr) (by positivity) two_pos.le (by positivity) (by linarith)).trans
    (elim_card_lam _ fill port (fun _ _ _ => And.right) equiv_gt) (by positivity) (by positivity) (by positivity) (by linarith)
  obtain ⟨c, f, h⟩ := one_lt_log round (by linarith) (by linarith)
  exact ⟨_, inferInstance, c, f, _, by omega, h⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
