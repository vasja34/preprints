-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.EvalDistinctEqComapSubmodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

namespace mvPowerSeriesImpIntermediateField

def SubmoduleParSubalgebraMatrixBindData (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => condValCondition v b = condValCondition v' b
def MaskCondition {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', SubmoduleParSubalgebraMatrixBindData ch v v' → d v e = d v' e

structure MaskedFourVertexModel (St E intermediateFieldFinInf Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → intermediateFieldFinInf → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace MaskedFourVertexModel
variable {St subgroupMaskedFourVertexModel E intermediateFieldFinInf Y Bl subalgebraEvalDistinctEqComapSubmodule ι : Type} [Fintype E] [Fintype Bl] [Fintype intermediateFieldFinInf] (S : MaskedFourVertexModel St E intermediateFieldFinInf Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ d : Fin 4 → E → F, adjoinEqTop (MaskCondition (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def IsAlgebraicSubringCondition (Q : intermediateFieldFinInf → ℕ → Prop) (st : Bl → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def matrixNeNatAbs [Fintype St] (i : ℕ) (Q : intermediateFieldFinInf → ℕ → Prop) (x : Bl → Fin 4 → Y → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ st : Bl → St, adjoinEqTop (S.IsAlgebraicSubringCondition Q st) * ∏ b, S.term i (st b) (x b)
def maskSubmodule (st : Bl → St) (ch : Option Bool) (p : Bl × E) : F := S.mask (st p.1) ch p.2
def trdegEqCardinal (i : ℕ) (v : Fin 4) (st : Bl → St) (x : Bl → Y → F) (d : Bl × E → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma mask_submodule_eq_mask (st : Bl → St) (ch) : wt (S.maskSubmodule st ch) = ∑ b, wt (S.mask (st b) ch) := by
  rw [wt, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (card_filter ..).symm

lemma term_mask_submodule (i : ℕ) (st : Bl → St) (x : Bl → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → Bl × E → F, adjoinEqTop (MaskCondition (S.maskSubmodule st) d) * ∏ v, S.trdegEqCardinal i v st (x · v) (d v) := by
  simp only [term, ← sum_identity_cond_false]
  refine Fintype.sum_equiv ⟨fun a v p => a p.1 v p.2, fun d b v e => d v (b, e), fun _ => rfl, fun _ => rfl⟩ _ _
    fun a => ?_
  rw [prod_mul_distrib, prod_identity, prod_comm]
  refine congrArg₂ _ (propext_exacts_eq ?_) rfl
  exact ⟨fun h ch p => h p.1 ch p.2, fun h b ch e => h ch (b, e)⟩

def encodeBoundMaskedFourVertexModel (enc : St → subgroupMaskedFourVertexModel) (dec : subgroupMaskedFourVertexModel → St) : MaskedFourVertexModel subgroupMaskedFourVertexModel E intermediateFieldFinInf Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

lemma encode_bound_identity [Fintype St] [Fintype subgroupMaskedFourVertexModel] {enc : St → subgroupMaskedFourVertexModel} {dec : subgroupMaskedFourVertexModel → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : Bl → Fin 4 → Y → F) : (S.encodeBoundMaskedFourVertexModel enc dec).matrixNeNatAbs i Q x = S.matrixNeNatAbs i Q x := by
  refine (Fintype.sum_of_injective (fun st b => enc (st b)) (fun a a' e => funext fun b => ?_) _ _
    (fun c hc => ?_) fun st => ?_).symm
  · rw [← h (a b), ← h (a' b)]; exact congrArg dec (congrFun e b)
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (c b)) ≠ c b := by
      by_contra hh
      exact hc ⟨fun b => dec (c b), funext fun b => by_contra fun k => hh ⟨b, k⟩⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    simp [term, encodeBoundMaskedFourVertexModel, hb, mono_eq_zero]
  · simp only [IsAlgebraicSubringCondition, term, encodeBoundMaskedFourVertexModel, h, if_true]

def signTypeMaskedFourVertexModel (S : MaskedFourVertexModel (subalgebraEvalDistinctEqComapSubmodule → F) E intermediateFieldFinInf Y) (v : Fin 4) (y : subalgebraEvalDistinctEqComapSubmodule ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure IntermediateFieldValMaskMaskData (S : MaskedFourVertexModel (subalgebraEvalDistinctEqComapSubmodule → F) E intermediateFieldFinInf Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, SubmoduleMonoCondition V i (evalDistinctEqComapSubmodule fun c => S.mask c ch)
  flag : SubmoduleMonoCondition V i (evalDistinctEqComapSubmodule S.flag)
  τ : ∀ v, SubmoduleMonoCondition V i (S.signTypeMaskedFourVertexModel v)

lemma finrank_eq_valuation_identity [Fintype subalgebraEvalDistinctEqComapSubmodule] [Fintype Y] (S : MaskedFourVertexModel (subalgebraEvalDistinctEqComapSubmodule → F) E intermediateFieldFinInf Y) {a R : ℕ} (h1 : card subalgebraEvalDistinctEqComapSubmodule + card intermediateFieldFinInf ≤ a)
    (h2 : card subalgebraEvalDistinctEqComapSubmodule + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.SrcCompatAevalIffTgtData i φ → S.IntermediateFieldValMaskMaskData V i := by
  obtain ⟨φ, k1Impl, k2Impl⟩ := exists_card_intermediate_field (M := Option Bool ⊕ Unit ⊕ Fin 4) (by simp)
    (Sum.elim (fun ch => ⟨_, evalDistinctEqComapSubmodule fun c => S.mask c ch⟩) (Sum.elim (fun _ => ⟨_, evalDistinctEqComapSubmodule S.flag⟩) fun v => ⟨_, S.signTypeMaskedFourVertexModel v⟩))
    (a := a) (R := R) (by
      rintro (m | m | m)
      · exact (Fintype.card_sum.trans_le (by omega) : card (subalgebraEvalDistinctEqComapSubmodule ⊕ E) ≤ a)
      · exact (Fintype.card_sum.trans_le h1 : card (subalgebraEvalDistinctEqComapSubmodule ⊕ intermediateFieldFinInf) ≤ a)
      · exact (by simpa using h2 : card (subalgebraEvalDistinctEqComapSubmodule ⊕ Y ⊕ E) ≤ a)) (by
      rintro (m | m | m) y
      · exact (congrArg abs (value_eq_zero_eval_distinct_eq_comap_submodule _ y)).trans_le (by simp)
      · exact (congrArg abs (value_eq_zero_eval_distinct_eq_comap_submodule _ y)).trans_le (by simp)
      · exact hR ..)
  exact ⟨φ, k1Impl, fun V i h => ⟨fun ch => k2Impl V i h (.inl ch), k2Impl V i h (.inr (.inl ())),
    fun v => k2Impl V i h (.inr (.inr v))⟩⟩

section maskInProof
variable [V : Val] {S : MaskedFourVertexModel (subalgebraEvalDistinctEqComapSubmodule → F) E intermediateFieldFinInf Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → Bl → subalgebraEvalDistinctEqComapSubmodule → F}

lemma submodule_gt_masked_four_vertex_model (hS : S.IntermediateFieldValMaskMaskData V i) (hc : ∀ b k, CompCondition (cd · b k)) (Q : intermediateFieldFinInf → ℕ → Prop) :
    HasSubmoduleBound (5000 * (card intermediateFieldFinInf + 1) * (card Bl + 1)) fun x => adjoinEqTop (S.IsAlgebraicSubringCondition Q (cd x)) := by
  refine submodule_in_proof_arg_comp (submodule_gt_elim hS.flag hc (submodule_gt fun k : intermediateFieldFinInf => submodule_gt_eval_distinct_eq_comap_submodule (a := fun x b => x (.inr (b, k)))
    (fun b => CompCondition.exists_arithmetic_abelian_heights _) (Q k))) ?_
  rw [Fintype.card_prod]
  nlinarith [Nat.zero_le (card Bl * card intermediateFieldFinInf)]

lemma submodule_gt_intermediate_field_val_mask_mask_data (hS : S.IntermediateFieldValMaskMaskData V i) (hc : ∀ b k, CompCondition (cd · b k)) (v : Fin 4) {y : (ι → F) → Bl → Y → F}
    (hy : ∀ b k, CompCondition (y · b k)) {d : (ι → F) → Bl × E → F} (hd : ∀ p, CompCondition (d · p)) :
    HasSubmoduleBound (card Bl) fun x => S.trdegEqCardinal i v (cd x) (y x) (d x) :=
  submodule_in_proof_arg_comp (submodule_gt_prod fun b => hS.τ v ι (fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k); exacts [hc _ _, hy _ _, hd _])) (by simp)

lemma submodule_gt_mask_submodule (hS : S.IntermediateFieldValMaskMaskData V i) (hc : ∀ b k, CompCondition (cd · b k)) {d : (ι → F) → Fin 4 → Bl × E → F}
    (hd : ∀ v p, CompCondition (d · v p)) : HasSubmoduleBound (3 * card Bl + 51 * card (Bl × E)) fun x => adjoinEqTop (MaskCondition (S.maskSubmodule (cd x)) (d x)) := by
  have := submodule_gt fun ch : Option Bool => submodule_gt_elim (hS.mask ch) hc (submodule_gt fun p : Bl × E =>
    submodule_gt fun v : Fin 4 => submodule_gt fun v' : Fin 4 => submodule_gt_arg_comp (CompCondition.exists_arithmetic_abelian_heights (.inr p)) ((hd v p).support_eq_algebra_map Sum.inl)
      ((hd v' p).support_eq_algebra_map Sum.inl) fun m a b => m = 1 → SubmoduleParSubalgebraMatrixBindData ch v v' → a = b)
  refine submodule_in_proof_const (submodule_in_proof_arg_comp this (by simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; omega))
    fun x => propext_exacts_eq ⟨fun h ch p v v' hm => h ch p hm v v', fun h ch p hm v v' => h ch p v v' hm⟩

lemma submodule_gt_equality_gadgets [Fintype subalgebraEvalDistinctEqComapSubmodule] (hS : S.IntermediateFieldValMaskMaskData V i) (Q : intermediateFieldFinInf → ℕ → Prop) {y : (ι → F) → Bl → Fin 4 → Y → F}
    (hy : ∀ b v k, CompCondition (y · b v k)) : HasSubmoduleBound (card (Bl × subalgebraEvalDistinctEqComapSubmodule) + 5000 * (card intermediateFieldFinInf + 2) * (card Bl + 1) + 55 * card (Bl × E))
      fun x => S.matrixNeNatAbs i Q (y x) := by
  let A := (ι ⊕ Bl × subalgebraEvalDistinctEqComapSubmodule) ⊕ Fin 4 × Bl × E
  have h1 : HasSubmoduleBound _ fun x : A → F => adjoinEqTop (MaskCondition (S.maskSubmodule fun b k => x (.inl (.inr (b, k)))) fun v p => x (.inr (v, p))) *
      ∏ v, S.trdegEqCardinal i v (fun b k => x (.inl (.inr (b, k)))) (fun b => y (fun j => x (.inl (.inl j))) b v)
        fun p => x (.inr (v, p)) :=
    (submodule_gt_mask_submodule hS (fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) fun _ _ => CompCondition.exists_arithmetic_abelian_heights _).mul (submodule_gt_prod fun v => submodule_gt_intermediate_field_val_mask_mask_data hS (fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) v
      (fun b k => (hy b v k).support_eq_algebra_map fun j => (.inl (.inl j) : A)) fun _ => CompCondition.exists_arithmetic_abelian_heights _)
  have h2 := submodule_card ((submodule_gt_masked_four_vertex_model (ι := ι ⊕ Bl × subalgebraEvalDistinctEqComapSubmodule) (cd := fun x b k => x (.inr (b, k))) hS (fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) Q).mul
    (submodule_card h1))
  refine submodule_in_proof_const (submodule_in_proof_arg_comp h2 ?_) fun x => ?_
  · rw [Fintype.card_prod (Fin 4)]
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [matrixNeNatAbs, term_mask_submodule, Sum.elim_inl, Sum.elim_inr]
    rw [← sum_identity_tactic_sign_type]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_identity_tactic_sign_type (A := Fin 4)]
end maskInProof
end MaskedFourVertexModel
end mvPowerSeriesImpIntermediateField
end
end ArithmeticProofFramework.DyadicCycleBound
