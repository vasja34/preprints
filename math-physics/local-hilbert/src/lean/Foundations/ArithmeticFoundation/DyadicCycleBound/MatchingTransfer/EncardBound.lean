-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.SetoidMembership
public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.SideIdle

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]

section
variable {I I' T T' U : Type} (equivRefl : I ≃ I') (eT : T ↪ T')
def equivReflToEmbedding : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  equivRefl.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
def extendEquivRefl (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F := Function.extend (equivReflToEmbedding equivRefl eT) y 0
lemma equiv_refl_identity_encard_bound (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : extendEquivRefl equivRefl eT y (equivReflToEmbedding equivRefl eT p) = y p :=
  (equivReflToEmbedding equivRefl eT).injective.extend_apply ..
lemma equiv_refl_eq_inl (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) : extendEquivRefl equivRefl eT y (equivRefl i, .inl (.inl b)) = y (i, .inl (.inl b)) :=
  equiv_refl_identity_encard_bound equivRefl eT y (i, .inl (.inl b))
lemma equiv_refl_eq_inr_encard_bound (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) : extendEquivRefl equivRefl eT y (equivRefl i, .inr u) = y (i, .inr u) :=
  equiv_refl_identity_encard_bound equivRefl eT y (i, .inr u)
lemma equiv_refl_eq_extend (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    extendEquivRefl equivRefl eT y (equivRefl i, .inl (.inr t)) = Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases q : ∃ s, eT s = t
  · obtain ⟨s, rfl⟩ := q
    exact (equiv_refl_identity_encard_bound equivRefl eT y (i, .inl (.inr s))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 s).symm
  · rw [Function.extend_apply' _ _ _ q, extendEquivRefl, Function.extend_apply']; · rfl
    rintro ⟨⟨_, (_ | s) | _⟩, h⟩ <;> simp [equivReflToEmbedding] at h
    exact q ⟨s, h.2⟩
lemma map_inl_map_inr_eq (y : I × ((Bool ⊕ T) ⊕ U) → F) : prImpl (extendEquivRefl equivRefl eT y) = prImpl y := by
  rw [inl_identity_exists_cont_continuous, inl_identity_exists_cont_continuous]
  simp only [InlIdentityInlCondition, equivRefl.surjective.forall, equivRefl.surjective.exists, equiv_refl_eq_inl, equiv_refl_eq_inr_encard_bound, equiv_refl_eq_extend, funext_iff, extend_iff,
    equivRefl.injective.eq_iff]
lemma y_eq_equiv_refl_encard_bound {y : I' × ((Bool ⊕ T') ⊕ U) → F} (h : ∀ p, (¬ ∃ a, equivReflToEmbedding equivRefl eT a = p) → y p = 0) :
    y = extendEquivRefl equivRefl eT fun p => y (equivReflToEmbedding equivRefl eT p) := funext fun p => by
  by_cases q : ∃ a, equivReflToEmbedding equivRefl eT a = p
  · obtain ⟨a, rfl⟩ := q; rw [equiv_refl_identity_encard_bound]
  · rw [h p q, extendEquivRefl, Function.extend_apply' _ _ _ q]; rfl
end

variable {J submoduleSubmonoidEnd R L S T : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype R] [Fintype L] [Fintype S] [Fintype T]
  {k t n w s D i : ℕ} {p : AddMonoidAlgebraData} {γ : ℝ}

structure MatrixSubmoduleSrcData (submoduleSubmonoidEnd R S T : Type) (k t n w : ℕ) where
  e₁ : Bool × Fin k ↪ Fin (t + 1)
  e₂ : Fin 3 × Fin k ↪ Fin w
  e₃ : Bool ⊕ R ↪ Fin w
  e₄ : submoduleSubmonoidEnd ↪ Fin t
  e₅ : Fin n ↪ Fin t
  e₆ : SubmoduleMatchingTransfer (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇ : SubmoduleMatrixSubmoduleSubmoduleCondition (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, e₆ (.inr (s, some (.inl b))) = .inl (s, b)

variable (E : MatrixSubmoduleSrcData submoduleSubmonoidEnd R S T k t n w) (g : ℕ → Equiv.Perm J) (M : ℕ)
  (A : Bool → (SubmoduleExistsNumberFieldMvPolynomial (Bool ⊕ R) w ⊕ Bool × L → F) → SubmoduleAddMonoidAlgebraFrame)

def MatrixSubmoduleSrcData.equivRefl (J : Type) : J × SubmoduleMatchingTransfer (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) := (Equiv.refl J).prodCongr E.e₆
def MatrixSubmoduleSrcData.sMemEval (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F) (z : J × L → F) (y : (J × SubmoduleMatchingTransfer (Bool ⊕ R)) × BtImpl (Bool ⊕ R) (t + 1) w → F) : SubmoduleAddMonoidAlgebraFrame :=
  inlGt E.e₁ E.e₂ E.e₃ A (comapIdentity g M E.e₄ E.e₅ c (finrankIdentityGrindRole g M c n)) (fun p => valuationLtOneOptSumUnivFive g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def MatrixSubmoduleSrcData.isOpenIsConnectedCondition (z : (J × (Bool ⊕ submoduleSubmonoidEnd) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (∀ p, (¬ ∃ a, equivReflToEmbedding (E.equivRefl J) E.e₇ a = p) → z (.inr p) = 0) *
    E.sMemEval g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p))) fun p => z (.inr (equivReflToEmbedding (E.equivRefl J) E.e₇ p))

variable {A}
lemma submodule_card_encard_bound (hA : ∀ b, HasSubmoduleBound s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    HasSubmoduleBound (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) + 50 * 2 ^ heightTransfer M * (n + card (SubmoduleSlotsIdle (t + 1) L) + 1) +
      1000 * (s + card (SubmoduleMatchingTransfer (Bool ⊕ R) × BtImpl (Bool ⊕ R) (t + 1) w) + card (SubmoduleBtImpl (Bool ⊕ R) k w L) + 1)))
      (E.isOpenIsConnectedCondition g M A) := by
  rcases isEmpty_or_nonempty J with hJImpl | hJImpl
  · exact submodule_in_proof_const one_gt fun z => by simp [MatrixSubmoduleSrcData.isOpenIsConnectedCondition, MatrixSubmoduleSrcData.sMemEval, inlGt]
  let ι := (J × (Bool ⊕ submoduleSubmonoidEnd) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w)
  have nodes := submodule_gt_prod fun j : J => submodule_gt_ring (κ := ι ⊕ J × SubmoduleSlotsIdle (t + 1) L)
    (submodule_card_slots_idle E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).2.trans_le hk))
    (Sum.elim (fun i => .inr (j, i)) fun p => .inl (.inr (equivReflToEmbedding (E.equivRefl J) E.e₇ ((j, p.1), p.2))))
  have valuationBoundCharTwoMid := elim_gt_setoid_membership g M E.e₄ E.e₅ (ι := ι) (fun p => .inl (.inl p)) (fun p => .inl (.inr p)) hn nodes
  have zero := submodule_gt fun p => submodule_gt_arg_comp (ι := ι) (.exists_arithmetic_abelian_heights (.inr p)) (.exists_arithmetic_abelian_heights (.inr p)) (.exists_arithmetic_abelian_heights (.inr p)) fun a _ _ =>
    (¬ ∃ a, equivReflToEmbedding (E.equivRefl J) E.e₇ a = p) → a = 0
  refine submodule_in_proof_arg_comp (submodule_in_proof_const (zero.mul valuationBoundCharTwoMid) fun z => congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg _ ?_))
    (le_of_eq ?_)
  · ext ((i | i) | i) <;> rfl
  · simp only [Fintype.card_prod J, Fintype.card_prod (J × _), Fintype.card_prod (_ ⊕ S)]; ring

lemma add_le_card_encard_bound (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) (z) :
    CoeffSupportCondition i (i + 1) (E.isOpenIsConnectedCondition g M A z) ∧ idealEqLog D (E.isOpenIsConnectedCondition g M A z) ≤ 2 ^ (card J * (card (SubmoduleBtImpl (Bool ⊕ R) k w L) + 4 * s)) :=
  ⟨(SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (.inl_mem_inr fun _ _ => (add_le_card_slots_idle _ _ _ A hA ..).1),
    mul_bound_in_proof_slots_idle.trans (prod_le_card_slots_idle fun _ => (add_le_card_slots_idle _ _ _ A hA ..).2)⟩

lemma elim_eq_equiv_refl (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ y, G y * (E.isOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * prImpl y) =
      ∑ y, G (extendEquivRefl (E.equivRefl J) E.e₇ y) * (E.sMemEval g M A c z y * prImpl y) := by
  simp only [MatrixSubmoduleSrcData.isOpenIsConnectedCondition, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _) (adjoinEqTop _), extend_identity]
  exact sum_congr rfl fun y _ => by
    change G (extendEquivRefl _ _ y) * (E.sMemEval g M A c z (fun p => extendEquivRefl _ _ y _) * prImpl (extendEquivRefl _ _ y)) = _
    simp only [equiv_refl_identity_encard_bound, map_inl_map_inr_eq]

lemma y_eq_equiv_refl {c z y} (h : E.isOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * prImpl y ≠ 0) :
    ∃ y₀, y = extendEquivRefl (E.equivRefl J) E.e₇ y₀ ∧ E.sMemEval g M A c z y₀ * prImpl y₀ ≠ 0 := by
  rw [MatrixSubmoduleSrcData.isOpenIsConnectedCondition, mul_assoc] at h
  have e := y_eq_equiv_refl_encard_bound (y := y) _ _ (prod_identity_indep (left_ne_zero_of_mul h))
  refine ⟨_, e, ?_⟩
  rw [← map_inl_map_inr_eq (E.equivRefl J) E.e₇, ← e]
  exact right_ne_zero_of_mul h

lemma equiv_refl_eq_inr (y : (J × SubmoduleMatchingTransfer (Bool ⊕ R)) × BtImpl (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    extendEquivRefl (E.equivRefl J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) = y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag]; exact equiv_refl_eq_inl (E.equivRefl J) E.e₇ y (j, _) r

def encardBoundMatchingTransfer (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma encard_bound_identity (y : (J × SubmoduleMatchingTransfer (Bool ⊕ R)) × BtImpl (Bool ⊕ R) (t + 1) w → F) : encardBoundMatchingTransfer (extendEquivRefl (E.equivRefl J) E.e₇ y) = logLeFinrank y := by
  funext b; simp only [encardBoundMatchingTransfer, logLeFinrank, equiv_refl_eq_inr]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : SubmoduleMaskElimMaskData D i p γ A) {c : J × (Bool ⊕ submoduleSubmonoidEnd) → F} {μ : J → J}
  (hμ : InlRoleUniqGrindData c μ)
include hk hn h hμ

theorem elim_identity_encard_bound : FilterExpConditionFibreNofun D i p (2 * card J) (card J * card L)
    (fun z : J × L → F => adjoinEqTop (∀ a b, InlInrCondition (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.isOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * prImpl y) fun _ y => encardBoundMatchingTransfer y := by
  obtain ⟨π, h1, h2⟩ := hμ.card_le_factorial (g := g) (D := M) E.e₄ E.e₅ hn
  refine (flat_gt (inl_gt_gt E.e₁ E.e₂ E.e₃ hk h h1) fun (z : J × L → F) p =>
    valuationLtOneOptSumUnivFive g M c (fun y => z (y, p.2.2)) p.2.1 p.1).congr (fun z => propext_exacts_eq ?_) fun z m => ?_
  · exact ⟨fun H y k => (h2 fun y => z (y, k)).1 (fun a b m => H a b m k) y,
      fun H a b m k => (h2 fun y => z (y, k)).2 (fun y => H y k) a b m⟩
  · simp only [elim_eq_equiv_refl, encard_bound_identity, MatrixSubmoduleSrcData.sMemEval]

theorem inl_le_encard_bound (z y) (H : E.isOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * prImpl y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * encardBoundMatchingTransfer y b := by
  obtain ⟨π, h1, -⟩ := hμ.card_le_factorial (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y, rfl, H'⟩ := y_eq_equiv_refl E g M H
  simp only [encard_bound_identity, equiv_refl_eq_inr]
  exact inr_le_mul_mask_cond E.e₁ E.e₂ E.e₃ hk h.mask h1 H' b

theorem elim_ne_inl : ∃ ρ : J × Bool × Bool → F, ∀ z y, E.isOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * prImpl y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, h1, -⟩ := hμ.card_le_factorial (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := inr_identity_mask_cond E.e₁ E.e₂ E.e₃ hk h.mask h1
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y, rfl, H'⟩ := y_eq_equiv_refl E g M H
  exact (equiv_refl_eq_inr E y r.1 r.2.1 r.2.2 _).trans (hρ _ _ H' ..)

theorem cut_out_in_weight_gt_inl_encard_bound (hValuePosSideIdle : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    CutOutInWeightImpl (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (comapIdentity g M E.e₄ E.e₅ c (finrankIdentityGrindRole g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j) * (E.isOpenIsConnectedCondition g M A (Sum.elim (Sum.elim c z) y) * prImpl y) := by
  obtain ⟨π, h1, -⟩ := hμ.card_le_factorial (g := g) (D := M) E.e₄ E.e₅ hn
  refine (((cut_out_in_weight_gt_inl E.e₁ E.e₂ E.e₃ hk hValuePosSideIdle h h1 fun j => α (E.equivRefl J j)).intermediate_field_gt (fun (z : J × L → F) p =>
    valuationLtOneOptSumUnivFive g M c (fun y => z (y, p.2.2)) p.2.1 p.1) ?_).mono (le_of_eq ?_)).congr fun z => ?_
  · rintro ⟨y, _ | _, i⟩ x x' e
    · simp only [if_pos_dif_pos_eq]
      split_ifs with t
      exacts [e _ (by simp [(ideal_span_grind_role t).2]), rfl]
    · simp only [ideal_span_identity_grind_role]
      split_ifs with t
      exacts [e _ (by simp [t.2, comap_identity_iff_ideal_span, t]), rfl]
  · have e1 : wt (fun j => α (E.equivRefl J j)) = wt α := card_equiv (E.equivRefl J) (by simp)
    rw [e1]
    simp [MatrixSubmoduleSrcData.equivRefl, E.flag]
  · simp only [elim_eq_equiv_refl, (E.equivRefl J).surjective.forall, equiv_refl_eq_inl, MatrixSubmoduleSrcData.sMemEval]

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
