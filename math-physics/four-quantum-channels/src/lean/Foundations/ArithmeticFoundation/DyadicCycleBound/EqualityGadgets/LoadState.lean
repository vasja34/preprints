-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.GaussianRealDistConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)


noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt → AddMonoidAlgebraData → ℕ → Prop}

lemma SubmoduleOrderReductionHypotheses.mono {𝒜 c nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ c' valuationSubringGaussianRealDistConditionMono N' K' hPowIdentityLoadState hDerivInProof Φ'} (h : SubmoduleOrderReductionHypotheses 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ) (hc : c ≤ c')
    (hR : nR ≤ valuationSubringGaussianRealDistConditionMono) (hN : N ≤ N') (hK : K ≤ K') (hY : oneLeMulOfOneLeOfOneLe ≤ hPowIdentityLoadState) (hX : toExtInProof ≤ hDerivInProof) (hΦ : Φ ≤ Φ') :
    SubmoduleOrderReductionHypotheses 𝒜 c' D valuationSubringGaussianRealDistConditionMono N' K' hPowIdentityLoadState s hDerivInProof Φ' := by
  obtain ⟨X, _, _, π, Ψ, hCommState, ⟨Y, _, e, hCommStateExistsCardComm, comm⟩, state, contDiffAtIdentity⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, hCommState.trans hX, ⟨Y, _, e, hCommStateExistsCardComm.trans hY, comm⟩, state.mono hc hR hN hK le_rfl,
    contDiffAtIdentity.trans hΦ⟩

lemma SubmoduleOrderReductionHypotheses.value_nonneg_load_state {𝒜 c nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ} (h : SubmoduleOrderReductionHypotheses 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ) : 0 ≤ toExtInProof := by
  obtain ⟨X, _, _, _, _, hCommState, _⟩ := h
  exact le_trans (Nat.cast_nonneg _) hCommState

lemma SubmoduleOrderReductionHypotheses.up {𝒜 c q nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ} (h : SubmoduleOrderReductionHypotheses 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ) (hK : K < 𝒜.z) (hq : 2 * c + 412 ≤ q) :
    SubmoduleOrderReductionHypotheses (𝒜.up q) 0 D nR N K oneLeMulOfOneLeOfOneLe s toExtInProof Φ := by
  obtain ⟨X, _, _, π, Ψ, hCommState, sym, state, contDiffAtIdentity⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, hCommState, sym, state.up hK hq, contDiffAtIdentity⟩

lemma SubmoduleFinAttributeCandData.add_identity_load_state (𝒜 : SubmoduleFinAttributeCandData) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp only [SubmoduleFinAttributeCandData.next, Nat.add_assoc]

structure LoadNodesIndexLoadData (𝒜 : SubmoduleFinAttributeCandData) (c nR K oneLeMulOfOneLeOfOneLe s B : ℕ) (toExtInProof : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  mapsToMemRep : c * oneLeMulOfOneLeOfOneLe < 2 ^ s
  nodes : toExtInProof ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.logHeightLeFinrankPreLam c ≤ 𝒜.nb
  inlUniformBounds : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ toExtInProof

def OrderReductionHypothesesSubmodule (hyp : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt → AddMonoidAlgebraData → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : SubmoduleFinAttributeCandData) nR N K oneLeMulOfOneLeOfOneLe s (B : ℕ) (toExtInProof Φ : ℝ), 𝒜.SubringLamCondition → 𝒜.OrderReductionHypotheses hyp → 𝒜.k + e ≤ 𝒜.km →
    LoadNodesIndexLoadData 𝒜 c' nR K oneLeMulOfOneLeOfOneLe s B toExtInProof → Φ ≤ B ^ 2 → SubmoduleOrderReductionHypotheses 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe (s + f) toExtInProof Φ →
    SubmoduleOrderReductionHypotheses (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * oneLeMulOfOneLeOfOneLe) s (w * toExtInProof) (l * Φ + c' * toExtInProof ^ 2)

lemma iff_forall_congr_exists_congr {e l w} : SubgroupEquivSubmoduleCondition hyp D D' e l w ↔ ∀ c, ∃ c' f, OrderReductionHypothesesSubmodule hyp D D' e l w c c' f := by
  refine forall_congr' fun c => exists_congr fun c' => exists_congr fun f => ⟨fun h => ?_, fun h => ?_⟩
  · intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy hk sd hΦ
    exact h 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy hk sd.load sd.mapsToMemRep sd.nodes hΦ sd.index sd.size sd.inlUniformBounds
  · intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy hk h1 h2 h3 hΦ h4 h5 h6Impl
    exact h 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy hk ⟨h1, h2, h3, h4, h5, h6Impl⟩ hΦ

namespace LoadNodesIndexLoadData
variable {𝒜 : SubmoduleFinAttributeCandData} {t c nR K oneLeMulOfOneLeOfOneLe s s' B : ℕ} {toExtInProof : ℝ}

lemma add_strict_bound_load_state (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma mul_lt_pow (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) : c * oneLeMulOfOneLeOfOneLe < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.mapsToMemRep

lemma index_bound (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) : nR ≤ 𝒜.nb := (Nat.le_add_right _ _).trans h.index

lemma mul_bound_in_proof_count (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.logHeightLeFinrankPreLam c ≤ 𝒜.nb := (Nat.mul_le_mul hn (pow_bound_le hc)).trans h.size

lemma mul_bound_in_proof_load_state (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ toExtInProof :=
  (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc)).trans h.inlUniformBounds

lemma inl_le_card (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ toExtInProof := by
  simpa using h.mul_bound_in_proof_load_state ht

lemma mono (h : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (hc : c ≤ t) (hs : s ≤ s') : LoadNodesIndexLoadData 𝒜 c nR K oneLeMulOfOneLeOfOneLe s' B toExtInProof where
  load := h.add_strict_bound_load_state hc
  mapsToMemRep := (h.mul_lt_pow hc).trans_le (sub_in_proof_enc_le_add_left hs)
  nodes := h.nodes
  index := le_trans (by gcongr) h.index
  size := h.mul_bound_in_proof_count (by gcongr) hc
  inlUniformBounds := h.mul_bound_in_proof_load_state hc

end LoadNodesIndexLoadData

structure OneLeMvPolynomialLoadLoadData (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  sqrt_le_add : l + a ≤ m
  mvPolynomialIteFalseRify : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  contDiffAtIdentity : a * m + b ≤ t
  inlUniformBounds : b ≤ w * t

lemma exists_exists_nat_ge_cast_nonneg {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, OneLeMvPolynomialLoadLoadData l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨m, (a * b + b) + (a + b * m) + (a * m + b) + u, ?_, by linarith, by linarith, by omega, by omega,
    by omega, ?_⟩
  · exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  · rw [div_le_iff₀' hw] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    exact_mod_cast Nat.le_add_left _ _

namespace OneLeMvPolynomialLoadLoadData
variable {l l' w : ℝ} {a b m t : ℕ} (h : OneLeMvPolynomialLoadLoadData l l' w a b m t)
include h

lemma card_inl_le_card (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) :=
  le_trans (by nlinarith) (Nat.mul_le_mul_right _ h.load)

lemma mul_bound_in_proof_equality_gadgets (oneLeMulOfOneLeOfOneLe : ℕ) : b * (a * oneLeMulOfOneLeOfOneLe) ≤ t * oneLeMulOfOneLeOfOneLe := by
  rw [← mul_assoc, mul_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h.load)

lemma finsupp_le_card (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ h.count

lemma index_bound (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  rw [add_assoc, ← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.finsupp_le_card B)) _

lemma resultant_iff_roots {𝒜 : SubmoduleFinAttributeCandData} {nR K oneLeMulOfOneLeOfOneLe s B : ℕ} {toExtInProof : ℝ} (sd : LoadNodesIndexLoadData 𝒜 t nR K oneLeMulOfOneLeOfOneLe s B toExtInProof) (e : ℕ) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) (hX : 0 ≤ toExtInProof) :
    LoadNodesIndexLoadData (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * oneLeMulOfOneLeOfOneLe) s (m * B) (w * toExtInProof) where
  load := (h.card_inl_le_card K).trans_lt sd.load
  mapsToMemRep := (h.mul_bound_in_proof_equality_gadgets oneLeMulOfOneLeOfOneLe).trans_lt sd.mapsToMemRep
  nodes := ((mul_le_of_le_one_left hX hw).trans sd.nodes).trans
    (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h.one_le))
  index := (h.index_bound nR B 𝒜.z).trans sd.index
  size := sd.mul_bound_in_proof_count ((Nat.le_add_left _ _).trans (h.finsupp_le_card B)) ((Nat.le_add_left _ _).trans h.load)
  inlUniformBounds := by
    have inlUniformBounds := sd.inlUniformBounds
    push_cast at inlUniformBounds ⊢
    calc (b : ℝ) * (𝒜.z * 𝒜.σ₁) ≤ w * t * (𝒜.z * 𝒜.σ₁) := mul_le_mul_of_nonneg_right h.inlUniformBounds (by positivity)
      _ = w * (t * (𝒜.z * 𝒜.σ₁)) := mul_assoc ..
      _ ≤ w * toExtInProof := mul_le_mul_of_nonneg_left inlUniformBounds hw0

lemma sqrt_le_pow_load_state {B : ℕ} {toExtInProof Φ : ℝ} (hl : 0 ≤ l) (hClosedBallMembership : 0 ≤ toExtInProof) (hX : toExtInProof ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * toExtInProof ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  calc l * Φ + a * toExtInProof ^ 2 ≤ l * B ^ 2 + a * B ^ 2 := by gcongr
    _ = (l + a) * B ^ 2 := by ring
    _ ≤ m ^ 2 * B ^ 2 := by gcongr; exact h.sqrt_le_add.trans     (le_self_pow₀ hm two_ne_zero)
    _ = (m * B : ℕ) ^ 2 := by push_cast; ring

lemma pow_bound_in_proof_load_state {toExtInProof Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ toExtInProof) :
    l' * (l * Φ + a * toExtInProof ^ 2) + b * (w * toExtInProof) ^ 2 ≤ l' * l * Φ + t * toExtInProof ^ 2 := by
  have hValuationIdentityLoadState : w * toExtInProof ≤ toExtInProof := mul_le_of_le_one_left hX hw
  have ht : (a * m + b : ℝ) ≤ t := by exact_mod_cast h.contDiffAtIdentity
  calc l' * (l * Φ + a * toExtInProof ^ 2) + b * (w * toExtInProof) ^ 2 = l' * l * Φ + (a * l' * toExtInProof ^ 2 + b * (w * toExtInProof) ^ 2) := by ring
    _ ≤ l' * l * Φ + (a * m * toExtInProof ^ 2 + b * toExtInProof ^ 2) := by gcongr; exact h.mvPolynomialIteFalseRify
    _ = l' * l * Φ + (a * m + b) * toExtInProof ^ 2 := by ring
    _ ≤ l' * l * Φ + t * toExtInProof ^ 2 := by gcongr

end OneLeMvPolynomialLoadLoadData

lemma OrderReductionHypothesesSubmodule.refl_impl (c : ℕ) : OrderReductionHypothesesSubmodule hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ _ _ _ _ _ h
  refine h.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by nlinarith) (by nlinarith)
    (one_mul _).ge ?_
  rw [one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma OrderReductionHypothesesSubmodule.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D' e l w c a f)
    (h' : OrderReductionHypothesesSubmodule hyp D' D'' e' l' w' a b g) (hc : OneLeMvPolynomialLoadLoadData l l' w a b m t) (hl : 0 ≤ l) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) : OrderReductionHypothesesSubmodule hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy hk sd hΦ H
  have hX := H.value_nonneg_load_state
  have hat : a ≤ t := (Nat.le_add_right _ _).trans hc.count
  have first := h 𝒜 nR N K oneLeMulOfOneLeOfOneLe (s + g) B toExtInProof Φ ok hy (by omega) (sd.mono hat (Nat.le_add_right _ _)) hΦ
    (add_assoc s g f ▸ H)
  have second := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ ok hy (by simpa only [add_assoc] using hk)
    (hc.resultant_iff_roots sd e hw0 hw hX) (hc.sqrt_le_pow_load_state hl hX sd.nodes hΦ) first
  rw [SubmoduleFinAttributeCandData.add_identity_load_state] at second
  exact second.mono ((Nat.le_add_left _ _).trans hc.load) (hc.index_bound ..)
    ((add_assoc ..).trans_le (Nat.add_le_add_left (hc.finsupp_le_card B) _)) (hc.card_inl_le_card K) (hc.mul_bound_in_proof_equality_gadgets oneLeMulOfOneLeOfOneLe)
    (mul_assoc ..).ge (hc.pow_bound_in_proof_load_state hw0 hw hX)

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
