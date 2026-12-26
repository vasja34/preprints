-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.Count

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
namespace CardNatAbsCondition
variable {T : ℕ}

def mvPolynomialIdentity (T i : ℕ) : BinaryVector T := fun j => if j.1 = i then 1 else 0

lemma add_eq_zero_cast_succ_char_two (i : ℕ) : mvPolynomialIdentity T i + mvPolynomialIdentity T i = 0 := funext fun _ => CharTwo.add_self_eq_zero _

def zModCastSuccCharTwo (c : BinaryVector T → ℕ) : ℕ → BinaryVector T → ℕ
  | 0, g => c g
  | i + 1, g => zModCastSuccCharTwo c i g + zModCastSuccCharTwo c i (g + mvPolynomialIdentity T i)

variable {c : BinaryVector T → ℕ} {m : ℕ}

lemma pow_bound_in_proof_cast_succ_char_two (h : ∀ g, c g ≤ m) : ∀ i g, zModCastSuccCharTwo c i g ≤ 2 ^ i * m
  | 0, g => by simpa [zModCastSuccCharTwo] using h g
  | i + 1, g => by
    have h1 := pow_bound_in_proof_cast_succ_char_two h i g
    have h2 := pow_bound_in_proof_cast_succ_char_two h i (g + mvPolynomialIdentity T i)
    rw [zModCastSuccCharTwo, pow_succ, mul_right_comm]; omega

lemma sum_identity_ring : ∀ i, ∑ g, zModCastSuccCharTwo c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [zModCastSuccCharTwo]
  | i + 1 => by
    have : ∑ g, zModCastSuccCharTwo c i (g + mvPolynomialIdentity T i) = ∑ g, zModCastSuccCharTwo c i g :=
      Equiv.sum_comp (Equiv.addRight (mvPolynomialIdentity T i)) (zModCastSuccCharTwo c i)
    simp only [zModCastSuccCharTwo, sum_add_distrib, this, sum_identity_ring i]; ring

lemma add_identity_cast_succ_char_two : ∀ i j, j < i → ∀ g, zModCastSuccCharTwo c i (g + mvPolynomialIdentity T j) = zModCastSuccCharTwo c i g
  | i + 1, j, h, g => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · rw [zModCastSuccCharTwo, zModCastSuccCharTwo, add_assoc, add_eq_zero_cast_succ_char_two, add_zero, add_comm]
    · rw [zModCastSuccCharTwo, zModCastSuccCharTwo, add_right_comm, add_identity_cast_succ_char_two i j l, add_identity_cast_succ_char_two i j l]

lemma single_induction_on_eq (h : ∀ j < T, ∀ g, c (g + mvPolynomialIdentity T j) = c g) (g) : c g = c 0 := by
  have : ∀ S : Finset (Fin T), c (∑ i ∈ S, Pi.single i (g i)) = c 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (Pi.single a 1 : BinaryVector T) = mvPolynomialIdentity T a := funext fun j => by simp [mvPolynomialIdentity, Pi.single_apply, Fin.ext_iff]
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with k | k <;> simp [k, e, h a a.2]
  simpa [univ_sum_single] using this univ

lemma sum_identity_cast_succ_char_two (g) : zModCastSuccCharTwo c T g = ∑ g, c g := by
  have k := single_induction_on_eq (add_identity_cast_succ_char_two (c := c) T)
  have := sum_identity_ring (c := c) T
  simp only [k, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
  rw [k]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma succ_iff (r : BinaryVector T → Fin (T + 1) → ℕ) : (∀ g i, r g i = zModCastSuccCharTwo c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + mvPolynomialIdentity T i) i.castSucc := by
  refine ⟨fun h g => ⟨h g 0, fun i => by rw [h, h, h]; rfl⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => exact (h g).1
  | succ i ih => rw [(h g).2, ih, ih]; rfl

variable [Val] {ι J : Type} [Fintype J]

lemma sum_gt_cast_succ_char_two {a : (ι → F) → J → F} (ha : ∀ j, CompCondition (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (hJImpl : card J ≤ 2 ^ T) : SubalgebraVal (100 * (card J + (T + 1) ^ 2)) fun x : BinaryVector T → ι → F =>
      adjoinEqTop (∑ g, wt (a (x g)) ≤ σ) := by
  let B := Fin (T + 1) × Fin (2 * T + 1)
  have v : ∀ g i k, CompCondition fun x : BinaryVector T × (ι ⊕ B) → F => x (g, .inr (i, k)) := fun _ _ _ => CompCondition.exists_arithmetic_abelian_heights _
  have : Nonempty (BinaryVector T × (ι ⊕ B)) := ⟨0, .inr (0, 0)⟩
  refine submodule_arg (elim_gt_arg_tag (prod_gt_arg_tag (submodule_gt_host (submodule_gt_host (count_impl (fun j => (ha j).support_eq_algebra_map fun i => (0, .inl i)) (v 0 0))
    (submodule_gt fun i : Fin T => submodule_gt_add _ (v 0 i.castSucc) (v (mvPolynomialIdentity T i) i.castSucc) (v 0 i.succ) (CompCondition.const 0)))
    (submoduleSubmoduleGtSlotsIdle.submodule_gt_const _ (v 0 (.last T)) (fun k => CompCondition.const (valuationLeOne (2 * T + 1) σ k)) (CompCondition.const 1) (CompCondition.const 1)))))
    (by simp [B]; nlinarith [Nat.zero_le (T ^ 2)]) fun x => ?_
  have hlt : ∀ (i : Fin (T + 1)) g, zModCastSuccCharTwo (fun g => wt (a (x g))) i g < 2 ^ (2 * T + 1) := fun i g =>
    calc _ ≤ 2 ^ i.1 * 2 ^ T := pow_bound_in_proof_cast_succ_char_two (fun g => (e_nn_real_le_mul _).trans hJImpl) i g
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  simp only [prod_identity, add_zero, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, and_true, true_iff, k_identity hσ,
    ← le_iff_lt_or_eq]
  refine (submoduleSubmoduleGtSlotsIdle.sum_eq_count_p (fun g p => valuationLeOne _ (zModCastSuccCharTwo (fun g => wt (a (x g))) p.1 g) p.2) fun b => ?_).symm
  rw [forall_and, ← succ_iff (c := fun g => wt (a (x g))) fun g i => normedFieldEqNorm fun k => b g (i, k)]
  refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (a_identity_sum_fin_eq_sum_range_extend_injective (h g p.1)) p.2, ?_⟩).trans
    (and_congr_right ?_)
  · rintro rfl g i
    exact k_identity (hlt i g)
  · rintro rfl
    simp only [k_identity (hlt _ _)]
    simp only [Fin.val_last, sum_identity_cast_succ_char_two, forall_const]

lemma sqrt_le_add {a : (ι → F) → J → F} (ha : ∀ j, CompCondition (a · j)) (σ : ℕ) (hJImpl : card J ≤ 2 ^ T) :
    SubalgebraVal (100 * (card J + (T + 1) ^ 2)) fun x : BinaryVector T → ι → F => adjoinEqTop (∑ g, wt (a (x g)) ≤ σ) := by
  rcases lt_or_ge σ (2 ^ (2 * T + 1)) with h | h
  · exact sum_gt_cast_succ_char_two ha h hJImpl
  refine submodule_arg (matrix_in_proof_add_bound.loc one_gt) le_rfl fun x => ?_
  rw [prod_const_one, one_identity_equivalence_loc]
  calc _ ≤ #univ * 2 ^ T := sum_le_card_nsmul _ _ _ fun g _ => (e_nn_real_le_mul _).trans hJImpl
    _ ≤ 2 ^ (2 * T + 1) := by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ σ := h

end CardNatAbsCondition
end
end ArithmeticProofFramework.DyadicCycleBound
