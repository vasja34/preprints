-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.Control
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CardBound

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)

noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

namespace LocPosCondition
variable {𝓛 : MatrixSubmoduleSrcData} {submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition subgroupInProof ι : Type} [Fintype submoduleMatrixSubmoduleSubmoduleCondition] [Fintype subgroupInProof]

lemma submodule_prod_congr_gt {matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer : Type} [Fintype matrixSubmoduleCenterInvariant] {l : ℕ} {E : (Ls ⊕ submoduleMatchingTransfer × BinaryVector l → F) → SubmoduleAddMonoidAlgebraFrame} {leCiSupBddAboveRangeLe : matrixSubmoduleCenterInvariant → Ls → F}
    {tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)} {v : (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (h : MatrixSubmoduleSubmoduleCondition E leCiSupBddAboveRangeLe tg v) (τ : Equiv.Perm matrixSubmoduleCenterInvariant) :
    MatrixSubmoduleSubmoduleCondition E (fun j => leCiSupBddAboveRangeLe (τ j)) (fun j => tg (τ j)) v := by
  have u : ∀ z, (∃! s : matrixSubmoduleCenterInvariant × submoduleMatchingTransfer, tg s.1 s.2 = z) → ∃! s : matrixSubmoduleCenterInvariant × submoduleMatchingTransfer, tg (τ s.1) s.2 = z := fun z =>
    ((τ.prodCongr (Equiv.refl submoduleMatchingTransfer)).existsUnique_congr fun _ => Iff.rfl).2
  have n : ∀ t, (∀ b j s, tg (τ j) s ≠ some (.inr (t, b))) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := fun t =>
    forall_congr' fun b => (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some (.inr (t, b)))).symm
  refine ⟨fun o => u _ (h.1 o), fun t => (h.2.1 t).imp (fun a b => u _ (a b)) (n t).2, fun x => ?_⟩
  rw [h.2.2]
  refine sum_congr rfl fun y _ => ?_
  simp only [n]
  exact congrArg _ (Equiv.prod_comp τ fun j => E (Sum.elim (leCiSupBddAboveRangeLe j) fun p =>
    (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)).symm

lemma submodule_identity_uniform_mordell_count_sharp_eq_root {matrixSubmoduleCenterInvariant submoduleMatchingTransfer : Type} [Fintype matrixSubmoduleCenterInvariant] [Fintype submoduleMatchingTransfer] (tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool))
    (τ : Equiv.Perm matrixSubmoduleCenterInvariant) : #{s : matrixSubmoduleCenterInvariant × submoduleMatchingTransfer | ∃ t, tg (τ s.1) s.2 = some (.inr t)} =
      #{s : matrixSubmoduleCenterInvariant × submoduleMatchingTransfer | ∃ t, tg s.1 s.2 = some (.inr t)} :=
  card_equiv (τ.prodCongr (Equiv.refl submoduleMatchingTransfer)) fun s => by simp

variable {ν : submoduleSlotsIdle ≃ SubalgebraInProof 𝓛} {padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition ↪ (Option subgroupInProof → F)} {TwoFamGenSymData : (ι → F) → Prop}
  {leCiSupBddAboveRangeLe : (ι → F) → 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.Ls → F} {tg : (ι → F) → 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)}
  {E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} {v : (ι → F) → (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) → SubmoduleAddMonoidAlgebraFrame} {s N q σ : ℕ}

lemma equiv_le_bind (hF : SubmoduleCard s fun x => elimAlgebraMapLowOrbitRangeActionData (submoduleControl ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)) (h1 : CardSubmoduleCondition 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card subgroupInProof + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.MatrixSubmoduleCenterInvariant,
    SubmoduleCard (s + N * q ^ 50) (fun x => elimAlgebraMapLowOrbitRangeActionData (submoduleControl ν) padicIntDistinct (fun j => leCiSupBddAboveRangeLe x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : BinaryVector 𝓛.T × 𝓛.TwoNegCondition, wt (fun s => inlTop ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => inlTop ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.submoduleMatchingTransfer := by
  have hr := h1.card_le_mul_disjoint_union (subgroupInProof := subgroupInProof) (q := q) (by omega)
  obtain ⟨τ, t1, t2⟩ := SubmoduleCard.card_bound_unpair_pair (q := q ^ 2)
    ((Equiv.prodAssoc (BinaryVector 𝓛.T) 𝓛.TwoNegCondition (Fin (𝓛.H + 1))).trans ((Equiv.refl _).prodCongr (.prodComm ..)))
    (unpairPair := 𝓛.Ls ⊕ 𝓛.submoduleMatchingTransfer × ((Bool ⊕ 𝓛.SubmoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit))
    ⟨fun s => .inr (s, .inl (.inl false)), fun _ _ h => by simpa using h⟩ hr h2 (by nlinarith)
  refine ⟨fun x => τ (elimAlgebraMapLowOrbitRangeActionData (submoduleControl ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)), (hF.comp t2).le ?_ fun x => rfl, fun x c => ?_⟩
  · have : Fact (2 ≤ q) := ⟨by omega⟩
    have : N * q + N * q * (q ^ 2) ^ 20 ≤ N * q ^ 50 := by
      have : N * q ≤ N * q ^ 1 := by simp
      rw [← pow_mul]; nb
    rw [Fintype.card_prod]; omega
  · have := t1 (elimAlgebraMapLowOrbitRangeActionData (submoduleControl ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (τ _) fun p => wt fun s => inlTop ν ((tg x p s).bind Sum.getLeft?)]
    exact this

theorem card_bound_eq_elim (c0 : padicIntDistinct none = 0) (c1 : ∀ t, padicIntDistinct (some t) none = 1)
    (hF : SubmoduleCard s fun x => elimAlgebraMapLowOrbitRangeActionData (submoduleControl ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x)) (hw : ∀ x, TwoFamGenSymData x → MatrixSubmoduleSubmoduleCondition E (leCiSupBddAboveRangeLe x) (tg x) (v x))
    (hc : ∀ x, TwoFamGenSymData x → #{p : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T)
    (h1 : CardSubmoduleCondition 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card subgroupInProof + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.submoduleMatchingTransfer ≤ 2 ^ 𝓛.T) : ∃ card_bound_card_condition : (ι → F) → ShapeKindData 𝓛,
    (∀ x, TwoFamGenSymData x → (card_bound_card_condition x).SubringLamCondition ∧ ∀ w, (card_bound_card_condition x).val E w = v x fun o => w (ν o)) ∧
    SubmoduleElimConditionActUse TwoFamGenSymData (s + N * q ^ 50 + N * q ^ 100) fun x (y : BinaryVector 𝓛.T × Option _) => y.2.elim 1 ((card_bound_card_condition x).submoduleMatrixSubmodule y.1) := by
  obtain ⟨τ, t1, t2⟩ := equiv_le_bind hF h1 h2 (by omega)
  have hw' := fun x hx => submodule_prod_congr_gt (hw x hx) (τ x)
  have hc' := fun x hx => (submodule_identity_uniform_mordell_count_sharp_eq_root (tg x) (τ x)).trans_le (hc x hx)
  have ho := fun x hx => submodule_in_proof_control (hw' x hx) (hc' x hx)
  exact ⟨_, fun x hx => ⟨bind_matrix_equiv_fin (ho x hx) (hw' x hx) h4 (t2 x), bind_matrix_identity_get_left_bind (ho x hx) (hw' x hx)⟩,
    control hw' c0 c1 t1 hc' h1 (le_trans (by nlinarith) h2) h3⟩

def valuationSubringSubalgebraUniformMordellCountSharpEqRoot (𝓛 : MatrixSubmoduleSrcData) : 𝓛.ValuationSubringInProof × BinaryVector 𝓛.T' ≃ SubalgebraInProof 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def uniformMordellCountSharpEqRoot (𝓛 : MatrixSubmoduleSrcData) : (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) ≃ (Unit → 𝓛.ValuationSubringInProof × BinaryVector 𝓛.T' → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) where
  toFun y _ o := 𝓛.submoduleCenterInvariant y (valuationSubringSubalgebraUniformMordellCountSharpEqRoot 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [MatrixSubmoduleSrcData.submoduleCenterInvariant, valuationSubringSubalgebraUniformMordellCountSharpEqRoot]
  right_inv w := by funext _ o j; simp [MatrixSubmoduleSrcData.submoduleCenterInvariant, valuationSubringSubalgebraUniformMordellCountSharpEqRoot]

lemma valuation_condition_identity {P : FrameFrameNormData} {k : ℕ} {R : Type} [Fintype R] {lab : R → Option (ℕ × Bool)}
    {f : (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) → SubmoduleAddMonoidAlgebraFrame} {V : (R → F) → (𝓛.ValuationSubringInProof × BinaryVector 𝓛.T' → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) → SubmoduleAddMonoidAlgebraFrame}
    (h : DepSubmoduleSubgroupEquivDepData P k (fun w : 𝓛.ValuationSubringInProof × BinaryVector 𝓛.T' → SubmoduleIdealMvPowerSeries (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) lab V) (hQ : 1 ≤ P.Q) (e : R ↪ BinaryVector 𝓛.T × Fin 𝓛.k₀)
    (L : (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) → SubmoduleAddMonoidAlgebraFrame) (h1 : ∀ y, CoeffSupportCondition 0 P.i₀ (L y)) (h2 : ∑ y, idealEqLog P.frameInProof.D (L y) ≤ 2 ^ P.c) :
    CoreCondition (2 * k / 2 ^ P.frameInProof.s) (comapBoundZeroLeOneLe P.frameInProof.H P.i₀ (∑ y, L y * f y)) (comapBoundZeroLeOneLe P.frameInProof.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : BinaryVector 𝓛.T × Fin 𝓛.k₀ → F, adjoinEqTop ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ LevelReduction.ValuationCondition P.σ lab fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.submoduleCenterInvariant y (valuationSubringSubalgebraUniformMordellCountSharpEqRoot 𝓛 o))) := by
  have H := h.2 Unit (by simpa) (fun w => L ((uniformMordellCountSharpEqRoot 𝓛).symm w)) (fun _ => h1 _)
    (by rwa [(uniformMordellCountSharpEqRoot 𝓛).symm.sum_comp fun y => idealEqLog P.frameInProof.D (L y)])
  rw [← (uniformMordellCountSharpEqRoot 𝓛).sum_comp, ← (uniformMordellCountSharpEqRoot 𝓛).sum_comp] at H
  simp only [Equiv.symm_apply_apply, Fintype.prod_unique, Fintype.sum_unique] at H
  convert H using 4 with y _ y
  · exact congrArg f ((uniformMordellCountSharpEqRoot 𝓛).left_inv y).symm
  simp only [← mul_identity_tactic_sign_type, mul_assoc]
  rw [range_identity_tactic_sign_type 0 e e.injective fun κ => adjoinEqTop (LevelReduction.ValuationCondition P.σ lab κ) * V κ fun o => 𝓛.submoduleCenterInvariant y (valuationSubringSubalgebraUniformMordellCountSharpEqRoot 𝓛 o)]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ => rfl).symm

lemma add_le_card {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixValFrameCellsData +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.TwoNegCondition * (u + card 𝓛.Ls + card 𝓛.submoduleMatchingTransfer) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ CardSubmoduleCondition 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.MatrixSubmoduleCenterInvariant * u ≤ A * 2 ^ 𝓛.T := by
  have cW : card 𝓛.MatrixSubmoduleCenterInvariant = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.TwoNegCondition) := by simp
  have e : A = 𝓛.k₀ + k + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixValFrameCellsData + (𝓛.H + 1) * 𝓛.π + (𝓛.H + 1) * card 𝓛.TwoNegCondition * u +
      (𝓛.H + 1) * card 𝓛.TwoNegCondition * (card 𝓛.Ls + card 𝓛.submoduleMatchingTransfer) + (𝓛.H + 1) := by rw [← hA]; ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [CardSubmoduleCondition, cW, mul_assoc, ← mul_add, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [cW, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

lemma pow_bound_in_proof_uniform_mordell_count_sharp_eq_root {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have hALeAdd : A * q ≤ 2 ^ T := (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega) q)).trans h
  have hA2 : A ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ hq).trans hALeAdd
  have hq2Impl : q ≤ 2 ^ T := (Nat.le_mul_of_pos_left _ (by omega)).trans hALeAdd
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by rw [two_mul, pow_add]
  clear h
  refine ⟨?_, by rw [e2]; gcongr, hq2Impl.trans (sub_in_proof_enc_le_add_left (by omega)), ?_⟩
  · rw [pow_succ, e2, mul_right_comm A, mul_comm 2]; gcongr
  · have h1 := Nat.mul_le_mul_right (2 ^ T) hA
    have h2 := Nat.le_mul_of_pos_right (k + 1) (Nat.two_pow_pos T)
    rw [add_assoc, add_mul] at h1
    omega

lemma pow_bound_in_proof_loc_pos_condition {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have p : ∀ i j, i ≤ j → N * q ^ i ≤ N * q ^ j := fun i j h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have h0 := p 0 1020 (by omega)
  have h1 := p 1 1020 (by omega)
  have h2 := p 50 1020 (by omega)
  have h3 := p 100 1020 (by omega)
  have h4 := p (1020 + 1) 1030 (by omega)
  have h5 := Nat.mul_le_mul_left (N * q ^ 1020) hq
  rw [pow_succ, ← mul_assoc] at h4
  rw [pow_zero] at h0
  rw [pow_one] at h1
  omega

end LocPosCondition
end
end ArithmeticProofFramework.DyadicCycleBound
