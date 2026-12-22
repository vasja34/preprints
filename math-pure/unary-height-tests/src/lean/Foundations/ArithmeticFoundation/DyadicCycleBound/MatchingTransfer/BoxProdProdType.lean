-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.CardMatrixCondition
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.IsAlgebraicIntermediateField

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma submodule_membership_to_ring_hom_eq_finrank {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma box_le_pow [Val] {T : ℕ} {ι : Type} [Fintype ι] {frameInProof : Frame} {h i : ℕ} {p q : AddBoxData} {f : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame}
    (H : Box frameInProof h i p f) (e : p.ep_impl = q.ep_impl) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box frameInProof h i q f := by
  obtain ⟨S, _, B, a, b, c, d⟩ := H
  have := Nat.mul_le_mul_right (2 ^ T) h1
  exact ⟨S, _, B, a.trans h4, b.mono h2 h3 fun _ _ => rfl,
    fun x => ⟨(c x).1.trans (pow_le_pow_right₀ one_le_two this), e ▸ (c x).2⟩, fun c' hc => e ▸ d c' (by omega)⟩

lemma sum_le_card_box_prod_prod_type {ValuationSubringValuationCondition : Type} [Fintype ValuationSubringValuationCondition] {b : ValuationSubringValuationCondition → ℝ} {act fl : ValuationSubringValuationCondition → ℕ} {S : ℝ} {N w x σ PrimrecPredEncCondition Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * PrimrecPredEncCondition ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ PrimrecPredEncCondition) (hCardBoundBoxProdProdType : card ValuationSubringValuationCondition * N ≤ PrimrecPredEncCondition) (hΔ : Δ ≤ PrimrecPredEncCondition * w)
    (hν : ν ≤ PrimrecPredEncCondition * w) : ∑ t, b t ≤ 2 * (card ValuationSubringValuationCondition * S - Δ - ν) := by
  refine (sum_le_sum fun t _ => hb t).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  have h1 : 2 * (x + 2) * (∑ t, fl t) * w ≤ PrimrecPredEncCondition * w :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hfl).trans (by linarith))
  have h2 := Nat.mul_le_mul_right w hact
  have h3 := Nat.mul_le_mul_right w hCardBoundBoxProdProdType
  rify at h1 h2 h3 hΔ hν
  push_cast
  linarith

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def submoduleMembershipSumProductFormulas (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def elimInlBoxProdProdType (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma elim_eq_submodule_membership (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (elimInlBoxProdProdType e q v)) = submoduleMembershipSumProductFormulas (fun v => y (e q v)) fun j => u (q, j) :=
  funext fun v => by rcases v with (_ | _) | _ <;> rfl

lemma sum_identity_box_prod_prod_type {A : Type} [Fintype Q] [Fintype A] (f : (BinaryVector T × Q → A → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ u : BinaryVector T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def Bd {ValuationSubringValuationCondition A dualNumber : Type} [Fintype ValuationSubringValuationCondition] [Fintype dualNumber] (fl : Bool × Bool → dualNumber → A) (σ : ℕ) (y : ValuationSubringValuationCondition → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma inr_gt_box_prod_prod_type [Val] [Fintype Q] {dualNumber : Type} [Fintype dualNumber] {s : ℕ} {IsOpenIsConnectedCondition : ((X ⊕ A₁) ⊕ A₂ → F) → SubmoduleAddMonoidAlgebraFrame} (h : HasSubmoduleBound s IsOpenIsConnectedCondition)
    (e : Q → X → Y) (fl : Bool × Bool → dualNumber → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × dualNumber) ≤ 2 ^ T) :
    ArgCondition (4 * (10 ^ 5 * (card (Q × dualNumber) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : BinaryVector T → Y ⊕ Q × (A₁ ⊕ A₂) → F => adjoinEqTop (Bd fl σ fun (t : BinaryVector T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : BinaryVector T × Q, IsOpenIsConnectedCondition fun v => x t.1 (elimInlBoxProdProdType e t.2 v) := by
  refine ((StarCastGtCondition.inl_mem_inr fun c : Bool × Bool => StarCastGtCondition.subring_linear_map (sum_gt_star_cast_gt_condition_mono (ι := Y ⊕ Q × (A₁ ⊕ A₂))
    (a := fun x (p : Q × dualNumber) => x (.inr (p.1, fl c p.2))) (fun _ => .exists_arithmetic_abelian_heights _) σ hT)).mul
    (StarCastGtCondition.det_log (submodule_gt_prod fun q => submodule_gt_ring h (elimInlBoxProdProdType e q)))).mono (by simp) (by simp) fun _ x => ?_
  simp only [prod_identity, Bd, submodule_membership_to_ring_hom_eq_finrank, Fintype.sum_prod_type, Fintype.prod_prod_type]

lemma mul_eq_inl [Fintype Q] {J submoduleSubmonoidEnd Kv S : Type} (z : BinaryVector T → Q × J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) (a b : BinaryVector T → Q × S → F) :
    submoduleSparseCompaction z * adjoinEqTop (a = b) = ∏ t, prImpl (fun j => isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a b) t (.inl j)) *
      adjoinEqTop (∀ j, isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a b) t (.inr (false, j)) = isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z a b) t (.inr (true, j))) := by
  rw [prod_mul_distrib, prod_identity, Fintype.prod_prod_type]
  exact congrArg₂ _ rfl (propext_exacts_eq ⟨fun e _ _ => by subst e; rfl, fun e => funext₂ fun g p => e (g, p.1) p.2⟩)

theorem exists_card_valuation_condition [Val] {frameInProof : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : AddMonoidAlgebraData} {p' : AddBoxData}
    (HI : CardMatrixCondition frameInProof.D i p x w s C) (hF : frameInProof.Flat i (i + 3) h) (Q J submoduleSubmonoidEnd : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd]
    (hQ : card Q ≤ W) (hJImpl : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card submoduleSubmonoidEnd ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.SignIdentityWittVectorCondition h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : frameInProof.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (inrComapEqValuation : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ ValuationCondition : (BinaryVector T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → ValuationCondition S) ∧
        Box frameInProof h (i + 3) p' fun y : BinaryVector T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          adjoinEqTop (ValuationCondition fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * submoduleSparseCompaction y) :
    Box frameInProof h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (submoduleSparseCompaction (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := AddSubgroupInProof x w)) := by
  obtain ⟨A₁, A₂, J', dualNumber, matrixCenterInvariant, _, _, _, _, _, F₁, IsOpenIsConnectedCondition, r, f₁, f₂, nm, isAdicCompleteIdealBoxProdProdType, subringBoxProdProdType, cF, cN, hL, hOneLeLogBoxProdProdType, hr, E₁, E₂, hnm, hCutEqMin⟩ :=
    HI J submoduleSubmonoidEnd N k τ hJImpl hN hK hk ((Nat.mul_le_mul_right _ hC).trans hw)
  obtain ⟨ValuationCondition, hG, hB⟩ := inrComapEqValuation J' subringBoxProdProdType
  choose b hb boxBoxProdProdType using hCutEqMin
  have hCNImpl : C * N ≤ E * N := Nat.mul_le_mul_right _ hC
  have hImageEqCardImageOfInjective : card (A₁ ⊕ A₂) ≤ E * N * w := by simpa using isAdicCompleteIdealBoxProdProdType.trans (Nat.mul_le_mul_right _ hCNImpl)
  have cs : C * N * (s + w) ≤ E * N * (s + w) := Nat.mul_le_mul_right _ hCNImpl
  have hCardIdentityBoxProdProdType : card (BinaryVector T × Q) ≤ 2 ^ T * W := by simpa using hQ
  have hCardEqMulLeMulBoxProdProdType : card (Q × dualNumber) ≤ W * (E * N) := by simpa using Nat.mul_le_mul hQ (cF.trans hCNImpl)
  have realAevalIff : ∀ z, CoeffSupportCondition 0 (i + 2) (IsOpenIsConnectedCondition z * prImpl (r z)) ∧ idealEqLog frameInProof.D (IsOpenIsConnectedCondition z * prImpl (r z)) ≤ 2 ^ (E * N * (s + w)) := fun z =>
    ⟨((hOneLeLogBoxProdProdType z).1.mono (by omega) le_rfl).mul (SignTypeExactsCondition.adjoin_eq_top _).ep_impl, mul_le_card.trans ((mul_le_of_le_one_right
      (value_nonneg _ _) (one_bound_add_monoid_algebra_sign_type _)).trans ((hOneLeLogBoxProdProdType z).2.trans (pow_le_pow_right₀ one_le_two cs)))⟩
  let fl : Bool × Bool → dualNumber → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  refine box_le_pow (Box.primes_enn_real_le_x (m := m) (e := 3) _ (fun y p => r (fun v => y (elimInlBoxProdProdType supIdentity p.1 v)) p.2) (fun p => (hr p.2).support_eq_algebra_map _)
    (inr_gt_box_prod_prod_type hL supIdentity fl σ (hCardEqMulLeMulBoxProdProdType.trans hT)) (fun y => ⟨?_, ?_⟩) (fun c hc => ?_) hB) rfl ?_ ?_ le_rfl ?_
  · refine mul_le_card.trans ((mul_le_of_le_one_left (value_nonneg _ _) (one_bound_add_monoid_algebra_sign_type _)).trans ?_)
    refine (prod_bound _ _).trans ((prod_le_prod₀ (fun _ _ => value_nonneg _ _) fun _ _ => (hOneLeLogBoxProdProdType _).2).trans ?_)
    rw [prod_const, card_univ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul cs hCardIdentityBoxProdProdType).trans ?_)
    rw [mul_comm (2 ^ T), ← mul_assoc, mul_comm _ W]
    exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) hm)
  · exact (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (CoeffSupportCondition.inl_mem_inr fun _ _ => (hOneLeLogBoxProdProdType _).1.mono (by omega) (by omega))
  · have hc' : c + card (BinaryVector T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + frameInProof.s ≤ h := by
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left ((Nat.mul_le_mul_right _ hCardIdentityBoxProdProdType).trans ?_) _) _) hc
      rw [mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ hm
    have R₁ := frame_in_proof_flat_condition (E₁.mono (Nat.le_mul_of_pos_left N hE) ((Nat.mul_le_mul_left _ (by omega)).trans cs))
      (E₂.mono hCNImpl cs) (hF.intermediate_field_gt le_rfl (by omega) (by omega)) (m' := E * N * w)
      (by rw [card_identity_flat_condition, ZMod.card]; exact Nat.pow_le_pow_right two_pos (le_trans (by simp) hImageEqCardImageOfInjective)) hc'
      (le_trans_add_le_add_left hp (Nat.mul_le_mul_right _ hCardIdentityBoxProdProdType)) fun z => isAlgebraicIntermediateFieldSparseCompaction (algebraicIndependentAlgebraic z.1 z.2.1 z.2.2)
    have R₂ := frame_gt_sum (T := T) (Q := Q) (c := c) (i := i + 2) (hF.intermediate_field_gt (by omega) (by omega) le_rfl)
      (fun z a => IsOpenIsConnectedCondition (submoduleMembershipSumProductFormulas z a) * prImpl (r (submoduleMembershipSumProductFormulas z a))) (fun z a => nm (submoduleMembershipSumProductFormulas z a)) b (fun _ _ => realAevalIff _)
      (m' := E * N * w) (by rw [card_identity_flat_condition, ZMod.card]; exact Nat.pow_le_pow_right two_pos hImageEqCardImageOfInjective)
      (by rw [mul_add] at hc'; omega) (fun ν c => (hb ν c).congr fun z => sum_eq_elim _) (fun _ y => Bd fl σ y)
      (fun z y => ValuationCondition fun t => r (submoduleMembershipSumProductFormulas (z (t.1, t.2.1)) (y (t.1, t.2.1))) (t.2.2, .inl (.inl true)))
      (fun z y z' y' e => ⟨fun H c => ?_, fun H => ?_⟩) fun z y valuationLePow valuationSubringBoxProdProdType nz => ?_
    · refine (R₁.trans (R₂.congr (fun z a a' => ?_) fun _ _ _ => rfl)).congr (fun z a a' => mul_eq_inl ..)
        fun z a a' => ?_
      · rw [elim_gt_sum_product_formulas]
        refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => congrArg₂ _ (propext_exacts_eq ?_) rfl
        rw [Bd, Prod.forall, Bool.forall_bool]
        rfl
      · rw [← sum_identity_box_prod_prod_type]
        refine sum_congr rfl fun u _ => ?_
        simp only [submoduleSparseCompaction, elim_eq_submodule_membership, prod_mul_distrib, ← mul_identity_tactic_sign_type, Fintype.prod_prod_type]
        exact mul_mul_mul_comm ..
    · refine le_trans (sum_le_sum fun t _ => le_of_eq (congrArg wt (funext fun j => ?_))) (H c)
      rcases c with ⟨_ | _, c⟩
      exacts [((hnm _ _ (e t)).2 c j).1.symm, ((hnm _ _ (e t)).2 c j).2.symm]
    · simpa only [(hnm _ _ (e _)).1] using H
    · refine (sum_le_card_box_prod_prod_type (Δ := frameInProof.Δ) (ν := card (BinaryVector T × Q) * card matrixCenterInvariant) (fun t => boxBoxProdProdType _ _ rfl (nz t)) ?_ ?_ hσ
        (Nat.mul_le_mul_right _ hCardIdentityBoxProdProdType) hΔ ?_).trans_eq ?_
      · have := not_le.1 (mt (hG _) valuationSubringBoxProdProdType)
        rw [submodule_membership_to_ring_hom_eq_finrank, show 64 * N * W * 2 ^ T = 64 * (2 ^ T * W * N) by ring] at this
        simpa only [submodule_membership_to_ring_hom_eq_finrank, Fintype.sum_prod_type] using this.le
      · have := sum_le_card_nsmul univ _ σ fun c _ => valuationLePow c
        rw [sum_comm, card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at this
        refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
        rw [Fintype.sum_prod_type, sum_add_distrib, add_comm]
        symm
        rw [Fintype.sum_bool]
        rfl
      · rw [mul_assoc _ N]
        refine Nat.mul_le_mul hCardIdentityBoxProdProdType (cN.trans ?_)
        rw [mul_comm C, mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      · simp only [Fintype.card_prod, Fintype.card_fin, card_identity_flat_condition, ZMod.card]
        push_cast
        ring
  · exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using Nat.mul_le_mul hQ hImageEqCardImageOfInjective) _) _
  · refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul hQ cs))
      (by simpa using Nat.mul_le_mul hQ hImageEqCardImageOfInjective)) _
    omega
  · exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) hJImpl)) _

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
