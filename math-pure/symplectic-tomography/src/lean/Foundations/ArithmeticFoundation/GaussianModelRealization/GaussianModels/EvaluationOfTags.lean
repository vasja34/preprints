-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.EvalDistinctCondition

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

variable {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I I' : Finset BinaryIndex} (w : MatrixTagMatrixData r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype μ']

theorem tag_in_proof_evaluation_of_tags : TagMatrixConditionTagLeSupOfLeLeft w.A.r w.B.r w.r := w.mul

theorem aeval_iff_evaluation_of_tags {u : w.A.C} (hu : PullAddSubmonoidCondition w.A u) (u' : w.B.C) : w.r.TagMatrixCondition (u, u') (w.A.pc PartitionPath.zero, u') := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [le_rfl_card_eq_linear_map _, w.aeval_iff_evaluation_of_tags x b u' hx hσ]

theorem aeval_iff_gaussian_models (u : w.A.C) {u' : w.B.C} (hu : PullAddSubmonoidCondition w.B u') : w.r.TagMatrixCondition (u, u') (u, w.B.pc PartitionPath.zero) := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [le_rfl_card_eq_linear_map _, w.aeval_iff_gaussian_models x b u hx hσ]

theorem extend_cond_aeval_iff_adjoin_identity {τ : w.A.R} (hτ : AevalIffCondition w.A τ) (τ' : w.B.R) : w.r.TagMatrixConditionTagPreorder (τ, τ') (w.A.pr PartitionPath.zero, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [le_rfl_gaussian_models _, w.extend_cond_aeval_iff_adjoin_identity x b τ' hx hσ]

theorem extend_cond_aeval_iff_planar_tensor_families (τ : w.A.R) {τ' : w.B.R} (hτ : AevalIffCondition w.B τ') : w.r.TagMatrixConditionTagPreorder (τ, τ') (τ, w.B.pr PartitionPath.zero) := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [le_rfl_gaussian_models _, w.extend_cond_aeval_iff_planar_tensor_families x b τ hx hσ]

theorem sub_membership_eq_one {I : Finset BinaryIndex} (F : InjectiveIdentityMatrixAgreeTagData r₀ I) :
    F.r.N (subMembership 0 fun _ => F.pr PartitionPath.zero) (subMembership 0 fun _ => F.pc PartitionPath.zero) (1 : Matrix Unit Unit ℚ) = 1 :=
  NNReal.eq (by simpa using filter_le_mul_eval_distinct_condition F Unit)

theorem aeval_iff_gt_evaluation_of_tags : RankMatrixCondition w.A w.r (fun u => (u, w.B.pc PartitionPath.zero)) fun τ => (τ, w.B.pr PartitionPath.zero) where
  matrixTagMatrixIccData := w.matrixTagMatrixIccData
  powIdentityEvaluationOfTags {ι κ} _ _ b a m := by
    have h := w.mul b a m (subMembership 0 fun _ : Unit => w.B.pr PartitionPath.zero) (subMembership 0 fun _ : Unit => w.B.pc PartitionPath.zero) 1
    rw [sub_membership_eq_one, mul_one,
      ← w.r.reindex_impl _ _ _ (Equiv.prodUnique ι Unit).symm (Equiv.prodUnique κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, subMembership]
    · funext i; simp [Tag.map, Tag.mul, subMembership]
    · ext k i; simp
  inr_extend_cond_target _ hu := aeval_iff_evaluation_of_tags w hu _
  inr_extend_cond _ hτ := extend_cond_aeval_iff_adjoin_identity w hτ _

theorem aeval_iff_gt : RankMatrixCondition w.B w.r (fun u => (w.A.pc PartitionPath.zero, u)) fun τ => (w.A.pr PartitionPath.zero, τ) where
  matrixTagMatrixIccData := w.matrixTagMatrixIccData
  powIdentityEvaluationOfTags {ι κ} _ _ b a m := by
    have h := w.mul (subMembership 0 fun _ : Unit => w.A.pr PartitionPath.zero) (subMembership 0 fun _ : Unit => w.A.pc PartitionPath.zero) 1 b a m
    rw [sub_membership_eq_one, one_mul,
      ← w.r.reindex_impl _ _ _ (Equiv.uniqueProd ι Unit).symm (Equiv.uniqueProd κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, subMembership]
    · funext i; simp [Tag.map, Tag.mul, subMembership]
    · ext k i; simp
  inr_extend_cond_target _ hu := aeval_iff_gaussian_models w _ hu
  inr_extend_cond _ hτ := extend_cond_aeval_iff_planar_tensor_families w _ hτ

variable {w} {ρ : PreorderSubMonotoneTagData w.r}
  (W : AddMonoidAlgebraCondition ρ (w.A.pc PartitionPath.zero, w.B.pc PartitionPath.zero) (w.A.pr PartitionPath.zero, w.B.pr PartitionPath.zero))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, PullAddSubmonoidCondition w.A (a i)) (ha' : ∀ i, PullAddSubmonoidCondition w.B (a' i)) (hb : ∀ k, AevalIffCondition w.A (b k)) (hb' : ∀ k, AevalIffCondition w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem eval_distinct_aeval_iff : FiniteMassSubmoduleSystem.rank (M := W.N) ((det_ne_zero_trunc_comap_eq q fun i => evalDistinct W (a i, w.B.pc PartitionPath.zero)).rectProd
      (mvPolynomialIffEval p' fun k => cardEqLinearMap W (w.A.pr PartitionPath.zero, b' k))) =
    FiniteMassSubmoduleSystem.rank (M := W.N) (det_ne_zero_trunc_comap_eq q fun i => evalDistinct W (a i, w.B.pc PartitionPath.zero)) *
      FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p' fun k => cardEqLinearMap W (w.A.pr PartitionPath.zero, b' k)) := by
  classical
  rw [(aeval_iff_gt_evaluation_of_tags w).eval_distinct_sub_membership W ha, (aeval_iff_gt w).sub_membership_matrix W hb', single_identity_identity_left, matrix_identity_gaussian_models, matrix_identity_decidable_eq,
    eval_distinct_sub_membership_card_eq_linear_map (a := fun i : ι × μ' => (a i.1, w.B.pc PartitionPath.zero))
      (b := fun k : μ × κ' => (w.A.pr PartitionPath.zero, b' k.2)) (fun i => aeval_iff_evaluation_of_tags w (ha i.1) _)
      (fun k => extend_cond_aeval_iff_planar_tensor_families w _ (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    TagMatrixConditionTagLeSupOfLeLeft.sub_membership (tag_in_proof_evaluation_of_tags w) (fun _ => w.A.pr PartitionPath.zero) a q (fun _ => w.B.pr PartitionPath.zero) (fun _ => w.B.pc PartitionPath.zero) 1,
    TagMatrixConditionTagLeSupOfLeLeft.sub_membership (tag_in_proof_evaluation_of_tags w) (fun _ => w.A.pr PartitionPath.zero) a q b' (fun _ => w.B.pc PartitionPath.zero) p', filter_le_mul_eval_distinct_condition, mul_sub]

include hb ha' in
theorem aeval_iff_single_identity : FiniteMassSubmoduleSystem.rank (M := W.N) ((mvPolynomialIffEval p fun k => cardEqLinearMap W (b k, w.B.pr PartitionPath.zero)).rectProd
      (det_ne_zero_trunc_comap_eq q' fun i => evalDistinct W (w.A.pc PartitionPath.zero, a' i))) =
    FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p fun k => cardEqLinearMap W (b k, w.B.pr PartitionPath.zero)) *
      FiniteMassSubmoduleSystem.rank (M := W.N) (det_ne_zero_trunc_comap_eq q' fun i => evalDistinct W (w.A.pc PartitionPath.zero, a' i)) := by
  classical
  rw [(aeval_iff_gt_evaluation_of_tags w).sub_membership_matrix W hb, (aeval_iff_gt w).eval_distinct_sub_membership W ha', single_identity_identity_left, matrix_identity_unit, matrix_identity_left, inf_comm,
    eval_distinct_sub_membership_card_eq_linear_map (a := fun i : μ × ι' => (w.A.pc PartitionPath.zero, a' i.2))
      (b := fun k : κ × μ' => (b k.1, w.B.pr PartitionPath.zero)) (fun i => aeval_iff_gaussian_models w _ (ha' i.2))
      (fun k => extend_cond_aeval_iff_adjoin_identity w (hb k.1) _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    TagMatrixConditionTagLeSupOfLeLeft.sub_membership (tag_in_proof_evaluation_of_tags w) (fun _ => w.A.pr PartitionPath.zero) (fun _ => w.A.pc PartitionPath.zero) 1
      (fun _ => w.B.pr PartitionPath.zero) a' q',
    TagMatrixConditionTagLeSupOfLeLeft.sub_membership (tag_in_proof_evaluation_of_tags w) b (fun _ => w.A.pc PartitionPath.zero) p (fun _ => w.B.pr PartitionPath.zero) a' q', filter_le_mul_eval_distinct_condition, sub_mul]

include ha ha' in
theorem eval_distinct_aeval_iff_evaluation_of_tags : FiniteMassSubmoduleSystem.rank (M := W.N) ((det_ne_zero_trunc_comap_eq q fun i => evalDistinct W (a i, w.B.pc PartitionPath.zero)).rectProd
      (det_ne_zero_trunc_comap_eq q' fun i => evalDistinct W (w.A.pc PartitionPath.zero, a' i))) =
    FiniteMassSubmoduleSystem.rank (M := W.N) (det_ne_zero_trunc_comap_eq q fun i => evalDistinct W (a i, w.B.pc PartitionPath.zero)) *
      FiniteMassSubmoduleSystem.rank (M := W.N) (det_ne_zero_trunc_comap_eq q' fun i => evalDistinct W (w.A.pc PartitionPath.zero, a' i)) := by
  classical
  rw [(aeval_iff_gt_evaluation_of_tags w).eval_distinct_sub_membership W ha, (aeval_iff_gt w).eval_distinct_sub_membership W ha', single_identity_identity_left, matrix_identity_gaussian_models, matrix_identity_left]
  have h := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (M := W.N)
    (det_ne_zero_trunc_comap_eq (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => evalDistinct W (a i.1, w.B.pc PartitionPath.zero))
    (det_ne_zero_trunc_comap_eq ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => evalDistinct W (w.A.pc PartitionPath.zero, a' i.2))
  have e : (Sum.elim (fun i : ι × μ' => evalDistinct W (a i.1, w.B.pc PartitionPath.zero))
      fun i : μ × ι' => evalDistinct W (w.A.pc PartitionPath.zero, a' i.2)) =
      fun i => evalDistinct W (elimTagLeSupOfLeLeft (w.A.pc PartitionPath.zero) (w.B.pc PartitionPath.zero) a a' μ μ' i) := by
    funext i; cases i <;> rfl
  rw [← matrix_identity_function, e, eval_distinct_sub_membership (by rintro (i | i); exacts [aeval_iff_evaluation_of_tags w (ha i.1) _, aeval_iff_gaussian_models w _ (ha' i.2)]),
    sub_membership_identity_gaussian_models w.matrixTagMatrixIccData (tag_in_proof_evaluation_of_tags w) (extend_cond_eq_exp _ ha q) (extend_cond_eq_exp _ ha' q') (filter_le_mul_eval_distinct_condition _ μ) (filter_le_mul_eval_distinct_condition _ μ')
      (fun i => aeval_iff_evaluation_of_tags w (ha i)) fun u j => aeval_iff_gaussian_models w u (ha' j),
    eval_distinct_sub_membership (a := fun i : ι × μ' => (a i.1, w.B.pc PartitionPath.zero)) fun i => aeval_iff_evaluation_of_tags w (ha i.1) _,
    eval_distinct_sub_membership (a := fun i : μ × ι' => (w.A.pc PartitionPath.zero, a' i.2)) fun i => aeval_iff_gaussian_models w _ (ha' i.2),
    TagMatrixConditionTagLeSupOfLeLeft.sub_membership (tag_in_proof_evaluation_of_tags w) (fun _ => w.A.pr PartitionPath.zero) a q (fun _ => w.B.pr PartitionPath.zero) (fun _ => w.B.pc PartitionPath.zero) 1,
    TagMatrixConditionTagLeSupOfLeLeft.sub_membership (tag_in_proof_evaluation_of_tags w) (fun _ => w.A.pr PartitionPath.zero) (fun _ => w.A.pc PartitionPath.zero) 1
      (fun _ => w.B.pr PartitionPath.zero) a' q',
    filter_le_mul_eval_distinct_condition, filter_le_mul_eval_distinct_condition] at h
  linarith

include hb hb' in
theorem aeval_iff_single_identity_evaluation_of_tags : FiniteMassSubmoduleSystem.rank (M := W.N) ((mvPolynomialIffEval p fun k => cardEqLinearMap W (b k, w.B.pr PartitionPath.zero)).rectProd
      (mvPolynomialIffEval p' fun k => cardEqLinearMap W (w.A.pr PartitionPath.zero, b' k))) =
    FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p fun k => cardEqLinearMap W (b k, w.B.pr PartitionPath.zero)) *
      FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p' fun k => cardEqLinearMap W (w.A.pr PartitionPath.zero, b' k)) := by
  classical
  have e : (Sum.elim (fun k : κ × μ' => cardEqLinearMap W (b k.1, w.B.pr PartitionPath.zero))
      fun k : μ × κ' => cardEqLinearMap W (w.A.pr PartitionPath.zero, b' k.2)) =
      fun k => cardEqLinearMap W (elimTagLeSupOfLeLeft (w.A.pr PartitionPath.zero) (w.B.pr PartitionPath.zero) b b' μ μ' k) := by
    funext k; cases k <;> rfl
  rw [(aeval_iff_gt_evaluation_of_tags w).sub_membership_matrix W hb, (aeval_iff_gt w).sub_membership_matrix W hb', single_identity_identity_left, matrix_identity_unit, matrix_identity_decidable_eq, ← matrix_identity_comap_submodule_eq_direct_sum, e,
    sub_membership_matrix (by rintro (k | k); exacts [extend_cond_aeval_iff_adjoin_identity w (hb k.1) _, extend_cond_aeval_iff_planar_tensor_families w _ (hb' k.2)]),
    sub_membership_identity_tag_le_sup_of_le_left w.matrixTagMatrixIccData (tag_in_proof_evaluation_of_tags w) (aeval_iff_eval_distinct_condition _ hb p) (aeval_iff_eval_distinct_condition _ hb' p') (filter_le_mul_eval_distinct_condition _ μ) (filter_le_mul_eval_distinct_condition _ μ')
      (fun k => extend_cond_aeval_iff_adjoin_identity w (hb k)) fun τ k => extend_cond_aeval_iff_planar_tensor_families w τ (hb' k), ← Matrix.one_kronecker_one,
    TagMatrixConditionTagLeSupOfLeLeft.sub_membership (tag_in_proof_evaluation_of_tags w) (fun _ => w.A.pr PartitionPath.zero) (fun _ => w.A.pc PartitionPath.zero) 1 (fun _ => w.B.pr PartitionPath.zero)
      (fun _ => w.B.pc PartitionPath.zero) 1, filter_le_mul_eval_distinct_condition, filter_le_mul_eval_distinct_condition]
  ring

theorem single_identity_eq_finrank {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, EvalDistinctCondition (F := w.A) (fun u => (u, w.B.pc PartitionPath.zero)) (fun τ => (τ, w.B.pr PartitionPath.zero)) W (U i))
    (hU' : ∀ i, EvalDistinctCondition (F := w.B) (fun u => (w.A.pc PartitionPath.zero, u)) (fun τ => (w.A.pr PartitionPath.zero, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = det_ne_zero_trunc_comap_eq q U) ∨ ∃ p, S = mvPolynomialIffEval p U)
    (hT : (∃ q, T = det_ne_zero_trunc_comap_eq q U') ∨ ∃ p, T = mvPolynomialIffEval p U') : FiniteMassSubmoduleSystem.rank (M := W.N) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := matrix_eq_eval_distinct_eval_distinct_condition hU q
    obtain ⟨a', q', ha', e'⟩ := matrix_eq_eval_distinct_eval_distinct_condition hU' q'
    rw [e, e']; exact eval_distinct_aeval_iff_evaluation_of_tags W ha ha' q q'
  · obtain ⟨a, q, ha, e⟩ := matrix_eq_eval_distinct_eval_distinct_condition hU q
    obtain ⟨b', p', hb', e'⟩ := matrix_identity_eval_distinct_condition hU' p'
    rw [e, e']; exact eval_distinct_aeval_iff W ha hb' q p'
  · obtain ⟨b, p, hb, e⟩ := matrix_identity_eval_distinct_condition hU p
    obtain ⟨a', q', ha', e'⟩ := matrix_eq_eval_distinct_eval_distinct_condition hU' q'
    rw [e, e']; exact aeval_iff_single_identity W ha' hb q' p
  · obtain ⟨b, p, hb, e⟩ := matrix_identity_eval_distinct_condition hU p
    obtain ⟨b', p', hb', e'⟩ := matrix_identity_eval_distinct_condition hU' p'
    rw [e, e']; exact aeval_iff_single_identity_evaluation_of_tags W hb hb' p p'

def tagEvaluationOfTags {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def IsCMCondition (I I' : Finset BinaryIndex) : Type := {p : PartitionPath BinaryIndex × PartitionPath BinaryIndex // TagCondition I p.1 ∧ TagCondition I' p.2}

def pullTagEvaluationOfTags (I I' : Finset BinaryIndex) (ρ₀ : PreorderSubMonotoneTagData r₀) :=
  ρ₀.pull (tagEvaluationOfTags fun p : IsCMCondition I I' => p.1.1.add p.1.2) (tagEvaluationOfTags fun p : IsCMCondition I I' => p.1.1.add p.1.2)

def pullTag (ρ : PreorderSubMonotoneTagData w.r) :=
  ρ.pull (tagEvaluationOfTags fun p : IsCMCondition I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (tagEvaluationOfTags fun p : IsCMCondition I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def IsCMCondition.aevalIff (I I' : Finset BinaryIndex) : IsCMCondition I I' := ⟨(PartitionPath.zero, PartitionPath.zero), aeval_iff_value_nonneg I, aeval_iff_value_nonneg I'⟩

theorem integral_identity_identity_evaluation_of_tags (ρ₀ : PreorderSubMonotoneTagData r₀) (ρ : PreorderSubMonotoneTagData w.r) :
    SrcSubMembershipConstSrcData (ρ := pullTagEvaluationOfTags I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCondition.aevalIff I I', 0⟩ ⟨IsCMCondition.aevalIff I I', 0⟩
      (ρ₀.U ⟨PartitionPath.zero, 0⟩ ⊔ ρ₀.K ⟨PartitionPath.zero, 0⟩) (ρ₀.K ⟨PartitionPath.zero, 0⟩)
      (ρ.U ⟨(w.A.pc PartitionPath.zero, w.B.pc PartitionPath.zero), 0⟩ ⊔ ρ.K ⟨(w.A.pr PartitionPath.zero, w.B.pr PartitionPath.zero), 0⟩)
      (ρ.K ⟨(w.A.pr PartitionPath.zero, w.B.pr PartitionPath.zero), 0⟩) where
  hA := congrArg (fun x => ρ₀.U ⟨x, 0⟩ ⊔ ρ₀.K ⟨x, 0⟩) (aeval_iff_eq_x PartitionPath.zero).1.symm
  hB := congrArg (fun x => ρ₀.K ⟨x, 0⟩) (aeval_iff_eq_x PartitionPath.zero).1.symm
  hA' := rfl
  hB' := rfl
  hN b a m := w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m (fun k => (b k).c.2) fun i => (a i).c.2

variable {ρ₀ : PreorderSubMonotoneTagData r₀} (m : AevalIffStepReadTagData ρ₀)

theorem read_condition_evaluation_of_tags {x : PartitionPath BinaryIndex} (hx : x.IsNonnegativeFiltration) (γ : ℝ → IsCMCondition I I') (h₀ : γ 0 = IsCMCondition.aevalIff I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = aevalIffEvalIff x y) (b : ℝ) :
    ReadCondition (ρ := pullTagEvaluationOfTags I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCondition.aevalIff I I', 0⟩ m.W W Unit ((m.F x).step b)
      (W.read Unit (ρ.aevalEqRange ⟨(w.A.pr PartitionPath.zero, w.B.pr PartitionPath.zero), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have L := integral_identity_identity_evaluation_of_tags ρ₀ ρ
  rw [← h₀] at L
  have e : (pullTagEvaluationOfTags I I' ρ₀).aevalEqRange ⟨γ 0, 0⟩ γ 0 b = subAevalIff ρ₀ x 0 b := by
    rw [subAevalIff, ← funext hγ, ← (aeval_iff_eq_x PartitionPath.zero).1, h₀]
    rfl
  have h := SrcSubMembershipConstSrcData.aeval_eq_range (ρ := pullTagEvaluationOfTags I I' ρ₀) (ρ' := pullTag ρ) (W := m.W) (W' := W) (γ := γ) L b
  rw [e, h₀] at h
  rw [m.step x hx]
  exact h

theorem exists_sub_read_condition_evaluation_of_tags (h : MatrixMoveTagData r₀) {S : m.W.N.Sub μ} (hS : SubSumMatrixCases (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I) μ S) :
    ∃ S' : W.N.Sub μ, ReadCondition (ρ := pullTagEvaluationOfTags I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCondition.aevalIff I I', 0⟩ m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, EvalDistinctCondition (F := w.A) (fun u => (u, w.B.pc PartitionPath.zero)) (fun τ => (τ, w.B.pr PartitionPath.zero)) W (U k)) ∧
        ((∃ q, S' = det_ne_zero_trunc_comap_eq q U) ∨ ∃ p, S' = mvPolynomialIffEval p U) := by
  refine SrcSubMembershipConstSrcData.log_eq_exp (ρ := pullTagEvaluationOfTags I I' ρ₀) (ρ' := pullTag ρ) (integral_identity_identity_evaluation_of_tags ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : TagCondition I x := ⟨hx, hI⟩
  exact ⟨_, read_condition_evaluation_of_tags W m hx (fun y => ⟨(aevalIffEvalIff x y, PartitionPath.zero), hx'.aeval_iff_eval_iff y, aeval_iff_value_nonneg I'⟩)
    (Subtype.ext (Prod.ext (ite_eq_left le_rfl) rfl)) (fun y => (aeval_iff_eq_x _).1) b, (aeval_iff_gt_evaluation_of_tags w).read_gt_eval_distinct_condition W h hx' b⟩

theorem exists_sub_read_condition (h : MatrixMoveTagData r₀) {T : m.W.N.Sub μ} (hT : SubSumMatrixCases (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I') μ T) :
    ∃ T' : W.N.Sub μ, ReadCondition (ρ := pullTagEvaluationOfTags I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCondition.aevalIff I I', 0⟩ m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, EvalDistinctCondition (F := w.B) (fun u => (w.A.pc PartitionPath.zero, u)) (fun τ => (w.A.pr PartitionPath.zero, τ)) W (U k)) ∧
        ((∃ q, T' = det_ne_zero_trunc_comap_eq q U) ∨ ∃ p, T' = mvPolynomialIffEval p U) := by
  refine SrcSubMembershipConstSrcData.log_eq_exp (ρ := pullTagEvaluationOfTags I I' ρ₀) (ρ' := pullTag ρ) (integral_identity_identity_evaluation_of_tags ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : TagCondition I' x := ⟨hx, hI⟩
  exact ⟨_, read_condition_evaluation_of_tags W m hx (fun y => ⟨(PartitionPath.zero, aevalIffEvalIff x y), aeval_iff_value_nonneg I, hx'.aeval_iff_eval_iff y⟩)
    (Subtype.ext (Prod.ext rfl (ite_eq_left le_rfl))) (fun y => (aeval_iff_eq_x _).2) b, (aeval_iff_gt w).read_gt_eval_distinct_condition W h hx' b⟩

end ArithmeticProofFramework.FlatRealization.TagReadTheory
