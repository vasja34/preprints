-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ArgsOps
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ScaleFlat
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.SubmoduleGtElim

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

open LevelReduction

def MatrixSubmoduleSubmoduleCondition {submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer : Type} [Fintype submoduleMatrixSubmoduleSubmoduleCondition] [Fintype matrixSubmoduleCenterInvariant] {l : ℕ} (E : (Ls ⊕ submoduleMatchingTransfer × BinaryVector l → F) → SubmoduleAddMonoidAlgebraFrame)
    (leCiSupBddAboveRangeLe : matrixSubmoduleCenterInvariant → Ls → F) (tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) (v : (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  (∀ o, ∃! s : matrixSubmoduleCenterInvariant × submoduleMatchingTransfer, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : matrixSubmoduleCenterInvariant × submoduleMatchingTransfer, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : submoduleMatrixSubmoduleSubmoduleCondition → SubmoduleIdealMvPowerSeries l, adjoinEqTop (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (leCiSupBddAboveRangeLe j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def elimAlgebraMapLowOrbitRangeActionData {submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer inrInl subgroupInProof : Type} (algebraMapInProof : Option submoduleSlotsIdle → inrInl → F) (padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition → subgroupInProof → F) (leCiSupBddAboveRangeLe : matrixSubmoduleCenterInvariant → Ls → F)
    (tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) (y : matrixSubmoduleCenterInvariant × (Ls ⊕ submoduleMatchingTransfer × (inrInl ⊕ subgroupInProof ⊕ Unit))) : F :=
  y.2.elim (leCiSupBddAboveRangeLe y.1) fun z => z.2.elim (algebraMapInProof ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (padicIntDistinct (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      adjoinEqTop (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def LowOrbitRangeActionData (P : FrameFrameNormData) (k σ₁ nR tNotMem G q₀ u : ℕ) (linearIndependentInProof : Bool → ℕ) {submoduleSlotsIdle Ls submoduleMatchingTransfer : Type} [Fintype submoduleSlotsIdle] [Fintype submoduleMatchingTransfer] {l : ℕ}
    (E : (Ls ⊕ submoduleMatchingTransfer × BinaryVector l → F) → SubmoduleAddMonoidAlgebraFrame) (f : (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (R submoduleMatrixSubmoduleSubmoduleCondition : Type) (_ : Fintype R) (_ : Fintype submoduleMatrixSubmoduleSubmoduleCondition) (lab : R → Option (ℕ × Bool)) (V : (R → F) → (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame),
    DepSubmoduleSubgroupEquivDepData P k f lab V ∧ card R ≤ nR ∧ card submoduleMatrixSubmoduleSubmoduleCondition ≤ nR ∧
    ∀ (factorialBound : Bool) (matrixSubmoduleCenterInvariant inrInl subgroupInProof : Type) [Fintype matrixSubmoduleCenterInvariant] [Fintype inrInl] [Fintype subgroupInProof] (algebraMapInProof : Option submoduleSlotsIdle ↪ (inrInl → F))
      (padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition ↪ (subgroupInProof → F)) (N q σ : ℕ), algebraMapInProof none = 0 → padicIntDistinct none = 0 → linearIndependentInProof factorialBound ≤ card matrixSubmoduleCenterInvariant → card matrixSubmoduleCenterInvariant * u ≤ N →
      q₀ + card inrInl + card subgroupInProof + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (leCiSupBddAboveRangeLe : (R → F) → matrixSubmoduleCenterInvariant → Ls → F) (tg : (R → F) → matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)),
        SubmoduleCard (N * q ^ 1020) (fun κ => elimAlgebraMapLowOrbitRangeActionData algebraMapInProof padicIntDistinct (leCiSupBddAboveRangeLe κ) (tg κ)) ∧
        (∀ κ, ValuationCondition σ₁ lab κ → G * #{s : matrixSubmoduleCenterInvariant × submoduleMatchingTransfer | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ tNotMem) ∧
        ∀ κ, factorialBound = true ∨ ValuationCondition σ₁ lab κ → MatrixSubmoduleSubmoduleCondition E (leCiSupBddAboveRangeLe κ) (tg κ) (V κ)

private def inrInlSubgroup {submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition inrInl subgroupInProof : Type} (algebraMapInProof : Option submoduleSlotsIdle → inrInl → F) (padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition → subgroupInProof → F)
    (o : Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) : inrInl ⊕ subgroupInProof ⊕ Unit → F :=
  Sum.elim (algebraMapInProof (o.bind Sum.getLeft?)) (Sum.elim (padicIntDistinct ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    adjoinEqTop ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma algebra_map_eq_zero_low_orbit_range_action_data {submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition inrInl subgroupInProof : Type} {algebraMapInProof : Option submoduleSlotsIdle → inrInl → F} {padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition → subgroupInProof → F}
    (hL : algebraMapInProof none = 0) (hw : padicIntDistinct none = 0) : inrInlSubgroup algebraMapInProof padicIntDistinct none = 0 := by
  ext (k | k | k) <;> simp [inrInlSubgroup, hL, hw]

private lemma algebra_map_eq_elim {submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer inrInl subgroupInProof : Type} (algebraMapInProof : Option submoduleSlotsIdle → inrInl → F) (padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition → subgroupInProof → F)
    (leCiSupBddAboveRangeLe : matrixSubmoduleCenterInvariant → Ls → F) (tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) :
    elimAlgebraMapLowOrbitRangeActionData algebraMapInProof padicIntDistinct leCiSupBddAboveRangeLe tg = fun y => y.2.elim (leCiSupBddAboveRangeLe y.1) fun z => inrInlSubgroup algebraMapInProof padicIntDistinct (tg y.1 z.1) z.2 := rfl

private lemma submodule_matrix_submodule_low_orbit_range_action_data {l a cardFactorial J M γ : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankConditionVal k ↪ Fin (a + 1))
    {cd : 𝓜.intermediateFieldFinInf → Fin cardFactorial → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition matrixSubmoduleCenterInvariant : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype submoduleMatrixSubmoduleSubmoduleCondition] [Fintype matrixSubmoduleCenterInvariant]
    {st : X → Λ → Option (Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool))} {op : X → C → (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} {v : (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame}
    (h : ParDisjointSpanSpanData.MatrixSubmoduleConditionMatrixSubmoduleAction γ st op matrixSubmoduleCenterInvariant J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (hopImpl : ∀ v c, op v c = 1 ∨ 𝓜.RelativeInequalityAt Λ (op v c)) (hinImpl : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (eqnCutSubIff : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (hvImpl : ∀ x, v x = ∑ y : submoduleMatrixSubmoduleSubmoduleCondition → SubmoduleIdealMvPowerSeries l, adjoinEqTop (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ParDisjointSpanSpanData.submoduleMatrixSubmoduleAction st op (Sum.elim x fun t => y t.1) v) :
    MatrixSubmoduleSubmoduleCondition (submoduleArgsOps e cd J M γ) (ParDisjointSpanSpanData.elimCanonicalHeights (matrixSubmoduleCenterInvariant := matrixSubmoduleCenterInvariant) e cd γ st op cl) (ParDisjointSpanSpanData.bindCanonicalHeights γ st op) v := by
  refine ⟨fun o => ParDisjointSpanSpanData.exists_matrix_submodule h (hinImpl o), fun t => (eqnCutSubIff t).imp
    (fun ht b => ParDisjointSpanSpanData.exists_matrix_submodule h (ht b)) fun ht b => (ParDisjointSpanSpanData.matrix_submodule_iff h _).2 (ht b), fun x => ?_⟩
  simp only [hvImpl, ParDisjointSpanSpanData.matrix_submodule_iff h, ParDisjointSpanSpanData.matrix_submodule_eq_submodule e cd h hl hc h0 hγ hopImpl]

private lemma dist_bound_le_card_low_orbit_range_action_data {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition : Type} [Fintype X] [Fintype Λ] [Fintype C]
    [Fintype submoduleSlotsIdle] {st : X → Λ → Option (Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition))} {op : X → C → (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame}
    (hX : 2 ^ I * card X ≤ a * n) (hinImpl : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + dist_bound_power_estimates (ParDisjointSpanSpanData.ArithmeticActionMatrixSubmodule st op v true)) + dist_bound_power_estimates (ParDisjointSpanSpanData.ArithmeticActionMatrixSubmodule st op v false)) ≤ a * (I + 2) * n + γ * card submoduleSlotsIdle := by
  have c1 := (Nat.mul_le_mul_right _ hG).trans hX
  have c2 := (Nat.mul_le_mul_right _ hG).trans h2
  have c3Impl := Nat.mul_le_mul_left γ (ParDisjointSpanSpanData.card_bound_matrix_submodule_action hinImpl)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, ParDisjointSpanSpanData.dist_bound_eq_add, ParDisjointSpanSpanData.dist_bound_identity_matrix_submodule_action]
  nlinarith

private lemma mul_bound_in_proof_low_orbit_range_action_data {x a n Z γ c : ℕ} (hx : x ≤ a * n) (h : 16 * a * Z * n ≤ c) : 2 * (x * (5 * Z * γ)) ≤ c * γ :=
  calc 2 * (x * (5 * Z * γ)) ≤ 2 * (a * n * (8 * Z * γ)) := by gcongr; omega
    _ = 16 * a * Z * n * γ := by ring
    _ ≤ c * γ := Nat.mul_le_mul_right γ h

theorem card_factorial_linear_independent {l a a' cardFactorial I n₀ k σ₁ J M γ : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} {P : FrameFrameNormData} (e : ∀ k, 𝓜.NumberFieldFinrankConditionVal k ↪ Fin (a' + 1))
    {cd : 𝓜.intermediateFieldFinInf → Fin cardFactorial → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {submoduleSlotsIdle : Type} [Fintype submoduleSlotsIdle]
    {f : (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (h : SubmoduleLabCondition 𝓜 P k σ₁ a I n₀ f) (hJImpl : J = a * I + 1) (hγ : 1 ≤ γ) (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (linearIndependentInProof : Bool → ℕ) (h2 : 2 * (a * (I + 2) * n₀ + γ * card submoduleSlotsIdle) ≤ linearIndependentInProof false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ linearIndependentInProof true * 2 ^ M) :
    LowOrbitRangeActionData P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I) (10 ^ 5 + 4 * 2 ^ J * γ + cardFactorial + (a' + 1) * (l + J)) (2 ^ M) linearIndependentInProof
      (submoduleArgsOps e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, submoduleMatrixSubmoduleSubmoduleCondition, iR, _, _, _, hSubmoduleLab, st, op, lab, V, argFrameLeCoreCondition, hR, hExpIdentityFrameLeCoreCondition, hX, hΛ, hC, hst, hopImpl, isIntegralRelativeInequalityAt, hgood, hinImpl,
    eqnCutSubIff, hV⟩ := h
  refine ⟨R, submoduleMatrixSubmoduleSubmoduleCondition, iR, hSubmoduleLab, lab, V, argFrameLeCoreCondition, hR, hExpIdentityFrameLeCoreCondition, ?_⟩
  intro factorialBound matrixSubmoduleCenterInvariant inrInl subgroupInProof _ _ _ algebraMapInProof padicIntDistinct N q σ hL hw hcap hN hq hσ hq₀
  have p0 : 0 < 2 ^ (a * I) := by positivity
  have isPrimeSubmoduleGtElim : 2 ^ J = 2 ^ (a * I) * 2 := by rw [hJImpl, pow_succ]
  have hLeMulOfPosRightIdentity := Nat.le_mul_of_pos_right (2 ^ J) hγ
  obtain ⟨cl, hl⟩ := value_eq_zero_power_estimates (A := Λ) (K := Fin J) (by simp; omega)
  have hCardEqMulLeMulRightLowOrbitRangeActionData : γ * card X ≤ a * n₀ := (Nat.mul_le_mul_right _ hG).trans hX
  have hValuePosLowOrbitRangeActionData : card X ≤ a * n₀ := (Nat.le_mul_of_pos_left _ hγ).trans hCardEqMulLeMulRightLowOrbitRangeActionData
  have hMulLeMulRightIdentity := Nat.mul_le_mul_right (2 ^ M * γ) hcap
  have hMatrixSubmoduleIdentity : ∀ κ, factorialBound = true ∨ ValuationCondition σ₁ lab κ → ParDisjointSpanSpanData.MatrixSubmoduleConditionMatrixSubmoduleAction γ (st · · κ) (op · · κ) matrixSubmoduleCenterInvariant J M := fun κ hκ => by
    refine ParDisjointSpanSpanData.matrix_submodule_matrix_submodule_action hγ h1 (by simp; omega) (le_trans ?_ hMulLeMulRightIdentity)
    cases factorialBound
    · obtain ⟨g1, g2⟩ := hgood κ (hκ.resolve_left (by simp))
      exact (Nat.mul_le_mul_left 2 (dist_bound_le_card_low_orbit_range_action_data (st := (st · · κ)) (op := (op · · κ)) hG hX (hinImpl κ) g1
        (by convert g2))).trans h2
    · have c1 := ParDisjointSpanSpanData.dist_bound_le_card_matrix_submodule_action (st := (st · · κ)) (op := (op · · κ)) hγ p0 (by simp; omega)
      exact (Nat.mul_le_mul_left 2 c1).trans (mul_assoc (linearIndependentInProof true) _ γ ▸ mul_bound_in_proof_low_orbit_range_action_data hValuePosLowOrbitRangeActionData h3)
  have hXN : card X ≤ N := by
    refine le_trans ?_ ((Nat.mul_le_mul_right _ hcap).trans hN)
    cases factorialBound
    · refine Nat.le_of_mul_le_mul_left (hCardEqMulLeMulRightLowOrbitRangeActionData.trans (le_trans ?_ (h2.trans_eq (by ring)))) hγ
      rw [mul_add a, add_mul]
      have : a * 2 * n₀ = 2 * (a * n₀) := by ring
      omega
    · refine hValuePosLowOrbitRangeActionData.trans (le_trans ?_ h3)
      exact Nat.mul_le_mul_right _ ((by omega : a ≤ 16 * a).trans (Nat.le_mul_of_pos_right _ p0))
  refine ⟨fun κ => ParDisjointSpanSpanData.elimCanonicalHeights e cd γ (st · · κ) (op · · κ) cl, fun κ => ParDisjointSpanSpanData.bindCanonicalHeights γ (st · · κ) (op · · κ), ?_,
    fun κ hκ => ?_, fun κ hκ => ?_⟩
  · rw [mul_assoc 4, mul_add (a' + 1)] at hq hq₀
    simp only [algebra_map_eq_elim]
    exact ParDisjointSpanSpanData.submodule_gt_elim_sum_product_formulas e cd hst hopImpl hJImpl hΛ hC cl (algebra_map_eq_zero_low_orbit_range_action_data hL hw) hγ h1 hN hXN (by omega) (by simp; omega)
      (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (hgood κ hκ).2
    convert ParDisjointSpanSpanData.matrix_submodule_bound (hMatrixSubmoduleIdentity κ (.inr hκ)) Sum.inr
  · exact submodule_matrix_submodule_low_orbit_range_action_data e hc h0 hγ (hMatrixSubmoduleIdentity κ hκ) hl (isIntegralRelativeInequalityAt · · κ) (hinImpl κ) (eqnCutSubIff κ) (hV κ)

end
end ArithmeticProofFramework.DyadicCycleBound
