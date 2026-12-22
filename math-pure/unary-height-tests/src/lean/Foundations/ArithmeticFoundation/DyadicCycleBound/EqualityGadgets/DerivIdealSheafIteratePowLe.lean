-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.LoadState

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)


noncomputable section

variable {D : Type} [Fintype D] {hyp : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt → AddMonoidAlgebraData → ℕ → Prop}

structure ResetLoadData (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace ResetLoadData
variable {c q C : ℕ} (h : ResetLoadData c q C)
include h

lemma deriv_ideal_sheaf_iterate_pow_le : 2 * 2 ^ q ≤ C := h.eq ▸ Nat.le_add_right _ _
lemma sqrt_le_pow_load_state : c * (c + 8) ≤ C := h.eq ▸ Nat.le_add_left _ _
lemma q_le_c : q ≤ C := by
  have := Nat.lt_two_pow_self (n := q)
  have := h.deriv_ideal_sheaf_iterate_pow_le
  omega
lemma add_mem_in_proof : c + 8 ≤ C := by
  have := h.reset
  have := h.q_le_c
  omega
lemma pow_pos_deriv_ideal_sheaf_iterate_pow_le (I : ℕ) : 0 < C ^ I := Nat.pow_pos (lt_of_lt_of_le (by omega) h.add_mem_in_proof)

lemma card_inl_le_card (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by nlinarith [h.add_mem_in_proof]

lemma finsupp_le_card (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h.sqrt_le_pow_load_state

lemma pow_bound_in_proof_deriv_ideal_sheaf_iterate_pow_le {z : ℕ} [Fact (2 ≤ z)] (Γ : RealDepData (Fin z) z) : (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  have hz : z ^ q ≤ z ^ C := pow_bound_in_proof_inst_fintype_priority h.q_le_c
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (Γ.up q).S + z ^ C = 2 ^ q * (Γ.S + z ^ q) + 1 * (0 + z ^ C) := by simp [RealDepData.up, RealDepData.logHeightLeFinrankPreLam]
    _ ≤ 2 ^ q * (Γ.S + z ^ C) + 2 ^ q * (Γ.S + z ^ C) := by gcongr; exact Nat.zero_le _
    _ = 2 * 2 ^ q * (Γ.S + z ^ C) := by ring
    _ ≤ C * (Γ.S + z ^ C) := Nat.mul_le_mul_right _ h.deriv_ideal_sheaf_iterate_pow_le

lemma range_polynomial_identity_le {z : ℕ} [Fact (2 ≤ z)] (Γ : RealDepData (Fin z) z) : Γ.logHeightLeFinrankPreLam c ≤ C * (Γ.S + z ^ C) := by
  have hq : c ≤ q := by have := h.reset; omega
  exact (pow_bound_le hq).trans ((Nat.le_add_right _ _).trans (h.pow_bound_in_proof_deriv_ideal_sheaf_iterate_pow_le Γ))

end ResetLoadData

structure LoadNodesIndexLoadDataDerivIdealSheafIteratePowLe (𝒜 : SubmoduleFinAttributeCandData) (C e I nR K oneLeMulOfOneLeOfOneLe s B : ℕ) (x : ℝ) : Prop where
  hAddBoundDerivIdealSheafIteratePowLe : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  mapsToMemRep : C ^ I * oneLeMulOfOneLeOfOneLe < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  inlUniformBounds : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace LoadNodesIndexLoadDataDerivIdealSheafIteratePowLe
variable {𝒜 : SubmoduleFinAttributeCandData} {c q C e I nR K oneLeMulOfOneLeOfOneLe s B : ℕ} {x : ℝ} (hc : ResetLoadData c q C)
  (sd : LoadNodesIndexLoadDataDerivIdealSheafIteratePowLe 𝒜 C e (I + 1) nR K oneLeMulOfOneLeOfOneLe s B x)
include hc sd

omit sd in
lemma finite_dimensional_eq_finrank_deriv_ideal_sheaf_iterate_pow_le (z : ℕ) : nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z :=
  calc nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * B * z + C * I * B * z := by
        have := hc.finsupp_le_card B
        gcongr nR + ?_ * z + _
    _ = nR + C * (I + 1) * B * z := by ring

omit sd in
lemma pow_bound_in_proof_equality_gadgets : C ^ I * (c * oneLeMulOfOneLeOfOneLe) ≤ C ^ (I + 1) * oneLeMulOfOneLeOfOneLe := by
  rw [pow_succ, mul_assoc]
  gcongr
  exact (Nat.le_add_right _ _).trans hc.add_mem_in_proof

lemma pow_bound_in_proof_deriv_ideal_sheaf_iterate_pow_le_equality_gadgets : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z := by
  refine le_trans ?_ sd.load
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.card_inl_le_card K)

lemma move (s' : ℕ) : LoadNodesIndexLoadData 𝒜 c nR K oneLeMulOfOneLeOfOneLe (s + s') ((c + 8) * B) x where
  load := by
    have := Nat.le_mul_of_pos_left (c * (K + 1) + 2) (hc.pow_pos_deriv_ideal_sheaf_iterate_pow_le I)
    have := sd.pow_bound_in_proof_deriv_ideal_sheaf_iterate_pow_le_equality_gadgets hc
    omega
  mapsToMemRep := ((Nat.le_mul_of_pos_left _ (hc.pow_pos_deriv_ideal_sheaf_iterate_pow_le I)).trans (pow_bound_in_proof_equality_gadgets hc)).trans_lt
    (sd.mapsToMemRep.trans_le (sub_in_proof_enc_le_add_left (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((finite_dimensional_eq_finrank_deriv_ideal_sheaf_iterate_pow_le hc _).trans sd.index)
  size :=
    calc c * ((c + 8) * B) * 𝒜.Γ.logHeightLeFinrankPreLam c ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul (hc.finsupp_le_card B) (hc.range_polynomial_identity_le _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
          gcongr
          exacts [le_trans (by omega) hc.add_mem_in_proof, by omega]
      _ ≤ 𝒜.nb := sd.size
  inlUniformBounds := by
    refine le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) sd.inlUniformBounds
    exact ((Nat.le_add_right _ _).trans hc.add_mem_in_proof).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma polynomial_identity_planar_tensor_families : LoadNodesIndexLoadDataDerivIdealSheafIteratePowLe ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1)) (c * oneLeMulOfOneLeOfOneLe) s B (x / 2) where
  hAddBoundDerivIdealSheafIteratePowLe := by simpa only [mul_add_one, add_assoc, add_comm e] using sd.hAddBoundDerivIdealSheafIteratePowLe
  load := pow_bound_in_proof_deriv_ideal_sheaf_iterate_pow_le_equality_gadgets (𝒜 := 𝒜) hc sd
  mapsToMemRep := (pow_bound_in_proof_equality_gadgets hc).trans_lt sd.mapsToMemRep
  nodes := by
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans sd.inlUniformBounds
    linarith [sd.nodes]
  index := (finite_dimensional_eq_finrank_deriv_ideal_sheaf_iterate_pow_le hc _).trans sd.index
  size :=
    calc C ^ (I + 1) * B * ((𝒜.Γ.up q).S + 𝒜.z ^ C) ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul_left _ (hc.pow_bound_in_proof_deriv_ideal_sheaf_iterate_pow_le _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ 𝒜.nb := sd.size
  inlUniformBounds := by
    have inlUniformBounds := sd.inlUniformBounds
    push_cast at inlUniformBounds ⊢
    rw [pow_succ] at inlUniformBounds
    linarith

end LoadNodesIndexLoadDataDerivIdealSheafIteratePowLe

private lemma pow_bound_in_proof_private {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  calc l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ 1 / 8 * ((c + 8) * x) ^ 2 + 1 / 8 * (c + 8) ^ 2 * x ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (c : ℝ)]
    _ = ((c + 8) * (x / 2)) ^ 2 := by ring

lemma OrderReductionHypothesesSubmodule.inl_bound {c q C e f I : ℕ} {l w : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : ResetLoadData c q C) {𝒜 : SubmoduleFinAttributeCandData} {nR N K oneLeMulOfOneLeOfOneLe s s' B : ℕ} {x : ℝ} (ok : 𝒜.SubringLamCondition) (hy : 𝒜.OrderReductionHypotheses hyp)
    (sd : LoadNodesIndexLoadDataDerivIdealSheafIteratePowLe 𝒜 C e (I + 1) nR K oneLeMulOfOneLeOfOneLe s B x) (H : SubmoduleOrderReductionHypotheses 𝒜 0 D nR N K oneLeMulOfOneLeOfOneLe (s + s' + f) x (((c + 8) * x) ^ 2)) :
    SubmoduleOrderReductionHypotheses ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B)) (c * (K + 1)) (c * oneLeMulOfOneLeOfOneLe) (s + s')
      (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.value_nonneg_load_state
  have hAddBoundDerivIdealSheafIteratePowLe : 𝒜.k + e ≤ 𝒜.km := le_trans (by rw [mul_add_one]; omega) sd.hAddBoundDerivIdealSheafIteratePowLe
  have sqrt_le_add : ((c + 8) * x) ^ 2 ≤ ((c + 8) * B : ℕ) ^ 2 := by
    push_cast
    gcongr
    exact sd.nodes
  have existsMatrixFull := h 𝒜 nR N K oneLeMulOfOneLeOfOneLe (s + s') ((c + 8) * B) x _ ok hy hAddBoundDerivIdealSheafIteratePowLe (sd.move hc s') sqrt_le_add H
  exact (existsMatrixFull.up (sd.move hc s').load hc.reset).mono le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (pow_bound_in_proof_private hl)

lemma OrderReductionHypothesesSubmodule.inl_strict_bound {c q C e f : ℕ} {l w : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : ResetLoadData c q C) (I : ℕ) : ∀ (𝒜 : SubmoduleFinAttributeCandData) (nR N K oneLeMulOfOneLeOfOneLe s B k' : ℕ) (x : ℝ), 𝒜.SubringLamCondition → 𝒜.OrderReductionHypotheses hyp →
    k' = 𝒜.k + e * I → LoadNodesIndexLoadDataDerivIdealSheafIteratePowLe 𝒜 C e I nR K oneLeMulOfOneLeOfOneLe s B x → SubmoduleOrderReductionHypotheses 𝒜 0 D nR N K oneLeMulOfOneLeOfOneLe (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : RealDepData (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      SubmoduleOrderReductionHypotheses { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * oneLeMulOfOneLeOfOneLe) s
        (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B _ x _ _ rfl sd H
    have load := sd.load
    rw [pow_zero, one_mul] at load
    exact ⟨𝒜.Γ, by simp, H.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by simp) (by simp)
      (by simp)⟩
  | succ I ih =>
    intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B k' x ok hy hk sd H
    obtain ⟨Γ, hΓ, H'⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' (x / 2) ok hy
      (by simp only [hk, mul_add_one, add_assoc, add_comm e]) (sd.polynomial_identity_planar_tensor_families hc)
      (h.inl_bound hl hw hc ok hy sd (by rwa [add_assoc]))
    refine ⟨Γ, hΓ.trans ?_, H'.mono le_rfl (LoadNodesIndexLoadDataDerivIdealSheafIteratePowLe.finite_dimensional_eq_finrank_deriv_ideal_sheaf_iterate_pow_le hc _) ?_ le_rfl (LoadNodesIndexLoadDataDerivIdealSheafIteratePowLe.pow_bound_in_proof_equality_gadgets hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (hc.pow_bound_in_proof_deriv_ideal_sheaf_iterate_pow_le _)
    · simpa only [mul_one] using LoadNodesIndexLoadDataDerivIdealSheafIteratePowLe.finite_dimensional_eq_finrank_deriv_ideal_sheaf_iterate_pow_le (nR := N) (I := I) (B := B) hc 1

lemma OrderReductionHypothesesSubmodule.one_lt_log {c e f : ℕ} {l w : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) :
    ∃ C, InjInjectivePadicValNatData hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, ResetLoadData c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B ok hy hAddBoundDerivIdealSheafIteratePowLe load mapsToMemRep index size inlUniformBounds H => ?_⟩
  have start : (B : ℝ) ^ 2 ≤ ((c + 8) * B) ^ 2 := by
    gcongr
    exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])
  obtain ⟨Γ, hΓ, H'⟩ := h.inl_strict_bound hl hw hc I 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B _ B ok hy rfl
    ⟨hAddBoundDerivIdealSheafIteratePowLe, load, mapsToMemRep, le_rfl, index, size, Nat.cast_le.2 inlUniformBounds⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl start)
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.add_mem_in_proof

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
