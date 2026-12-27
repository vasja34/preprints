-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ExpMulReflTransGen
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Reindex
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ExponentialColumnBounds
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.AddIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace MvPolynomialMatrix
section

theorem value_nonneg_planar_tensor_families (e : MvPolynomialMatrix A) : 0 ≤ e.idealMembership := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_bound_in_proof_comap_submodule (e : MvPolynomialMatrix A) (l) : ‖e.d l‖ ≤ e.idealMembership :=
  le_ciSup (f := fun l => ‖e.d l‖) (Finite.bddAbove_range _) l
theorem max_identity_comap_submodule (e : MvPolynomialMatrix A) (e' : MvPolynomialMatrix B) : (e.mul e').idealMembership = max e.idealMembership e'.idealMembership := by
  refine le_antisymm (Real.iSup_le ?_ (le_max_of_le_left e.value_nonneg_planar_tensor_families)) (max_le ?_ ?_)
  · rintro (l | l)
    exacts [le_max_of_le_left (e.norm_bound_in_proof_comap_submodule l), le_max_of_le_right (e'.norm_bound_in_proof_comap_submodule l)]
  · exact Real.iSup_le (fun l => (e.mul e').norm_bound_in_proof_comap_submodule (.inl l)) (value_nonneg_planar_tensor_families _)
  · exact Real.iSup_le (fun l => (e.mul e').norm_bound_in_proof_comap_submodule (.inr l)) (value_nonneg_planar_tensor_families _)
theorem product_submodules_le_sum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, MvPolynomialMatrix (A p)) : (productSubmodules e).idealMembership ≤ ∑ p, (e p).idealMembership := by
  have h0 (p) : 0 ≤ (e p).idealMembership := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => le_trans ?_ (single_le_sum (fun p _ => h0 p) (mem_univ l.1)))
    (sum_nonneg fun p _ => h0 p)
  exact le_ciSup (f := fun l' => ‖(e l.1).d l'‖) (Finite.bddAbove_range _) l.2
theorem eval_iff_eq_mul_planar_tensor_families (e : MvPolynomialMatrix A) {t : ℝ} (ht : 0 ≤ t) : (e.evalIff t).idealMembership = t * e.idealMembership :=
  Eq.symm ((Real.mul_iSup_of_nonneg ht _).trans (iSup_congr fun l => (norm_smul_of_nonneg ht (e.d l)).symm))
theorem i_sup_congr_euclidean_space_eq (e : MvPolynomialMatrix A) : e.matrixGeneralLinearGroup.idealMembership = e.idealMembership :=
  iSup_congr fun l => show ‖recKroneckerTrace (e.d l)‖ = ‖e.d l‖ by simp [recKroneckerTrace, EuclideanSpace.norm_eq]
omit [Fintype A] in
theorem ZXCondition.refl_impl (e : MvPolynomialMatrix A) : e.ZXCondition e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem ZXCondition.trans {e e' e'' : MvPolynomialMatrix A} (h : e.ZXCondition e') (h' : e'.ZXCondition e'') : e.ZXCondition e'' := Relation.ReflTransGen.trans h h'
theorem ZXCondition.loc_comap_submodule {e e' : MvPolynomialMatrix A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.supportLeUniv z ≤ e'.supportLeUniv fun l => r l (z (h l))) : e.ZXCondition e' :=
  (Loc.loc_in_proof_mv_polynomial_matrix_loc _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
    (prod_mem_submonoid _ fun l _ => ProdCoeSortCondition.z_mod_iff (z := e.d l) fun _ _ _ _ hx _ => congrArg (f l) (hx l rfl)) hT hw).eval_distinct hn
theorem ZXCondition.comap_submodule {e e' : MvPolynomialMatrix A} (h : e.ZXCondition e') (f : B → A) : (e.comapSubmodule f).ZXCondition (e'.comapSubmodule f) :=
  h.lift (MvPolynomialMatrix.comapSubmodule · f) fun _ _ ho hl => ⟨ho, hl.comap_submodule f⟩
theorem ZXCondition.up {e e' : MvPolynomialMatrix A} (h : e.ZXCondition e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).ZXCondition (e'.up c') :=
  (h.lift (MvPolynomialMatrix.up · c) fun _ _ ho hl => ⟨ho, hl.up le_rfl⟩).trans (((Loc.refl_impl e').up hc).eval_distinct (CramerGeneratesSolutionsGlobalData.refl_impl e'))
theorem ZXCondition.mul {e e' : MvPolynomialMatrix A} {f f' : MvPolynomialMatrix B} (h : e.ZXCondition e') (h' : f.ZXCondition f') : (e.mul f).ZXCondition (e'.mul f') :=
  (h.lift (MvPolynomialMatrix.mul · f) fun _ _ ho hl => ⟨ho.mul (CramerGeneratesSolutionsGlobalData.refl_impl f), hl.mul (Loc.refl_impl f)⟩).trans
    (h'.lift e'.mul fun _ _ ho hl => ⟨(CramerGeneratesSolutionsGlobalData.refl_impl e').mul ho, (Loc.refl_impl e').mul hl⟩)
theorem ZXCondition.matrix_general_linear_group {e e' : MvPolynomialMatrix A} (h : e.ZXCondition e') : e.matrixGeneralLinearGroup.ZXCondition e'.matrixGeneralLinearGroup :=
  h.lift MvPolynomialMatrix.matrixGeneralLinearGroup fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg recKroneckerTrace h).trans value_eq_zero_mv_polynomial_matrix_loc)
    fun ⟨l', h⟩ => ⟨l', congrArg recKroneckerTrace h⟩, hl.matrix_general_linear_group⟩
theorem ZXCondition.eval_iff {e e' : MvPolynomialMatrix A} (h : e.ZXCondition e') {t : ℝ} (ht : 0 ≤ t) : (e.evalIff t).ZXCondition (e'.evalIff t) :=
  h.lift (MvPolynomialMatrix.evalIff · t) fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, hl.eval_iff ht⟩

private theorem mul_one_hp (e : MvPolynomialMatrix A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.supportLeUniv x = 0) (φ : (∀ l, e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = aevalIdentitySubmonoid (φ x = ω)) : e.MvPolynomialLenData := by
  have hp (ω : A) (z) : (sub_polynomial_matrix_congruence A).T ω z = aevalIdentitySubmonoid (z () = ω) := (aeval_identity_identity_trans 1).trans (mul_one _)
  have hp' (z) : (sub_polynomial_matrix_congruence A).supportLeUniv z = 0 := (add_zero _).trans sum_const_zero
  constructor
  · exact (Loc.loc_in_proof_mv_polynomial_matrix_loc (e' := sub_polynomial_matrix_congruence A) (fun x _ => φ x) (fun _ _ _ h => congrArg φ (funext fun l => h l (hd l)))
      (fun _ => 1) (submonoid_membership 1) (fun ω x => (hT ω x).trans ((one_mul _).trans (hp ω fun _ => φ x)).symm)
      fun _ x _ => ((hw x).trans (hp' _).symm).le).eval_distinct fun l => Or.inl (hd l)
  · exact (Loc.loc_in_proof_mv_polynomial_matrix_loc (e := sub_polynomial_matrix_congruence A) (fun x => φ.symm (x ())) (fun l _ _ h => by rw [h () (hd l).symm])
      (fun _ => 1) (submonoid_membership 1) (fun ω x => by rw [hT, one_mul, φ.apply_symm_apply (x ())]; exact hp ω x)
      fun _ x _ => by rw [hw, hp']).eval_distinct fun _ => Or.inl rfl

theorem inl_inr_comap_submodule : ((sub_polynomial_matrix_congruence A).mul (sub_polynomial_matrix_congruence B)).MvPolynomialLenData := by
  refine mul_one_hp _ (by rintro (l | l) <;> rfl) (fun x => (inl_identity_mv_polynomial_matrix_loc ..).trans (by simp [supportLeUniv, sub_polynomial_matrix_congruence]))
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) fun _ => p.2,
      fun x => funext (by rintro (l | l) <;> rfl), fun _ => rfl⟩ fun ω x => ?_
  refine (congrArg₂ (· * ·) (aeval_identity_identity_trans 1) (aeval_identity_identity_trans 1)).trans ?_
  rw [mul_one, mul_one, ← aeval_identity_identity_planar_tensor_families]
  exact congrArg aevalIdentitySubmonoid (propext ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
theorem product_submodules_gt_comap_submodule {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (productSubmodules fun p => sub_polynomial_matrix_congruence (A p)).MvPolynomialLenData := by
  refine mul_one_hp _ (fun _ => rfl) (fun x => (product_submodules_eq_sum ..).trans (by simp [supportLeUniv, sub_polynomial_matrix_congruence]))
    ⟨fun x p => x ⟨p, ()⟩, fun ω l => ω l.1, fun _ => rfl, fun _ => rfl⟩ fun ω x => ?_
  refine (prod_congr rfl fun p _ => (aeval_identity_identity_trans 1).trans (mul_one _)).trans ((aeval_identity_identity_submonoid _).symm.trans ?_)
  exact congrArg aevalIdentitySubmonoid (propext funext_iff.symm)
theorem add_zero_sum_const_zero : (sub_polynomial_matrix_congruence A).matrixGeneralLinearGroup.MvPolynomialLenData :=
  mul_one_hp _ (fun _ => value_eq_zero_mv_polynomial_matrix_loc) (fun _ => (add_zero _).trans sum_const_zero) (Equiv.funUnique Unit A)
    fun _ _ => (aeval_identity_identity_trans 1).trans (mul_one _)
theorem eval_iff_planar_tensor_families (t : ℝ) : ((sub_polynomial_matrix_congruence A).evalIff t).MvPolynomialLenData :=
  mul_one_hp _ (fun _ => smul_zero t) (fun _ => (eval_iff_eq_mul_mv_polynomial_matrix_loc ..).trans (by simp [supportLeUniv, sub_polynomial_matrix_congruence]))
    (Equiv.funUnique Unit A) fun _ _ => (aeval_identity_identity_trans 1).trans (mul_one _)
end
end MvPolynomialMatrix

theorem matrix_in_proof_comap_submodule {s : ℝ} {t t' u u' : MvPolynomialMatrix A} (h : t.ZXCondition t') (h' : u.ZXCondition u') : (evalEqZero s t u).ZXCondition (evalEqZero s t' u') :=
  (z_x_condition_mv_polynomial_matrix_shift h h' _).up _
theorem matrix_comap_submodule {s : ℝ} {b b' : κ → MvPolynomialMatrix A} {a a' : ι → MvPolynomialMatrix A} (h : ∀ k, (b k).ZXCondition (b' k))
    (h' : ∀ i, (a i).ZXCondition (a' i)) (m : Matrix κ ι ℚ) : (adjoinIdentity s b a m).ZXCondition (adjoinIdentity s b' a' m) :=
  (z_x_condition_mv_polynomial_matrix_shift (MvPolynomialMatrix.relation_refl_trans_gen h) (MvPolynomialMatrix.relation_refl_trans_gen h') _).up _
theorem comap_submodule_identity_planar_tensor_families (e : B ≃ A) (s G : ℝ) (b : κ → MvPolynomialMatrix A) (a : ι → MvPolynomialMatrix A) (m : Matrix κ ι ℚ) :
    (adjoinIdentity s (fun k => (b k).comapSubmodule e) (fun i => (a i).comapSubmodule e) m).ex F G = (adjoinIdentity s b a m).ex F G := by
  classical
  refine congrArg (KroneckerMapTraceEnd.ex F G) (congrArg₂ KroneckerMapTraceEnd.up ?_ (by rw [Fintype.card_congr e]))
  refine comap_submodule_identity_mv_polynomial_matrix_shift s (MvPolynomialMatrix.detEqFromCols b) (MvPolynomialMatrix.detEqFromCols a) (Prod.map id e) (Prod.map id e) fun f => ?_
  refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
    Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  exact congrArg (· * _) (if_congr e.injective.eq_iff.symm rfl rfl)
theorem adjoin_identity_identity (s G : ℝ) (t u : MvPolynomialMatrix A) :
    (adjoinIdentity s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (evalEqZero s t u).ex F G := by
  refine KroneckerMapTraceEnd.not_not_ite_true_eq F G ?_ ?_
  · convert adjoin_identity_matrix_exp_identity (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () () 1
    ext
    simp
  · convert z_x_condition_adjoin_identity (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()
    ext
    simp
theorem one_identity_comap_submodule [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → EuclideanPlane := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hT (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) * (if c' = α then 1 else 0) =
      if c = c' then 1 else 0 := by simp [eq_comm]
  have hU (z : Unit ⊕ Unit → A) : (KroneckerMapTraceEnd.mvPolynomialIdentity A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 := by
    refine if_congr ⟨fun h => h _ _, fun h => ?_⟩ rfl rfl
    rintro (l | l) (l' | l')
    exacts [rfl, h, h.symm, rfl]
  have hw (z) : (KroneckerMapTraceEnd.mvPolynomialIdentity A y).supportLeUniv z = 0 := (add_zero _).trans sum_const_zero
  have hw' (k z) : (integral_identity_identity_evaluation_of_tags s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) k).supportLeUniv z = 0 :=
    (inl_identity_mv_polynomial_matrix_shift ..).trans (by simp [MvPolynomialMatrix.supportLeUniv, MvPolynomialMatrix.sub_polynomial_matrix_congruence])
  have h0 : (KroneckerMapTraceEnd.mvPolynomialIdentity A y).T ≠ 0 := fun h =>
    one_ne_zero (((hU _).trans (ite_eq_left rfl)).symm.trans (congrFun h fun _ => Classical.arbitrary A))
  have hV : Flat.vleft y = s := by
    rw [vleft_identity_exists_flat y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), vleft_eq_dist]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [evalEqZero, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, KroneckerMapTraceEnd.not_not_ite_true_eq F G (b := KroneckerMapTraceEnd.mvPolynomialIdentity A y), KroneckerMapTraceEnd.ex, ite_eq_right h0, KroneckerMapTraceEnd.z_mod_eq_vleft, hV, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero]
  · refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw' _ z).trans (hw _).symm).le
    rw [prod_const_one, one_mul]
    exact Eq.symm ((hU _).trans (hT _ _).symm)
  · refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw z).trans (hw' _ _).symm).le
    rw [prod_const_one, one_mul]
    exact (hU _).trans (hT _ _).symm
theorem eval_iff_identity_comap_submodule (hF : F.IsPositivelyHomogeneous) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → MvPolynomialMatrix A) (a : ι → MvPolynomialMatrix A)
    (m : Matrix κ ι ℚ) : (adjoinIdentity (t * s) (fun k => (b k).evalIff t) (fun i => (a i).evalIff t) m).ex F (t * G) =
      (adjoinIdentity s b a m).ex F G := by
  refine Eq.trans (congrArg (KroneckerMapTraceEnd.ex F (t * G)) ?_) (KroneckerMapTraceEnd.eval_iff_identity_exp_mul_refl_trans_gen F hF (adjoinIdentity s b a m) ht)
  have h {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (adjoinIdentity s b a m).leftInvSourceEq y w c = (adjoinIdentity s b a m).leftInvSourceEq y' w' c' := by rw [hy, hw, hc]
  refine h (funext ?_) (funext ?_) ?_
  · have e : (!₂[0, t * s] : EuclideanPlane) = t • !₂[0, s] := by
      ext i
      fin_cases i <;> simp
    rintro ((_ | l) | (_ | l))
    · exact (congrArg₂ (· + ·) (smul_zero t).symm e).trans (smul_add ..).symm
    · exact (congrArg _ e).trans (smul_add ..).symm
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l))
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
  · change 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem exacts_flat_gt (a : ι → MvPolynomialMatrix A) : (MvPolynomialMatrix.detEqFromCols a).matrixGeneralLinearGroup = MvPolynomialMatrix.detEqFromCols fun i => (a i).matrixGeneralLinearGroup := by
  simp only [MvPolynomialMatrix.matrixGeneralLinearGroup, MvPolynomialMatrix.detEqFromCols]
  congr 1
  funext o
  cases o
  exacts [MvPolynomialMatrix.value_eq_zero_mv_polynomial_matrix_loc, rfl]
theorem transpose_identity {F F' : Flat} (h : ExpMulCondition F F') (s G : ℝ) (b : κ → MvPolynomialMatrix A) (a : ι → MvPolynomialMatrix A)
    (m : Matrix κ ι ℚ) : (adjoinIdentity s b a m).ex F' G =
      (adjoinIdentity s (fun i => (a i).matrixGeneralLinearGroup) (fun k => (b k).matrixGeneralLinearGroup) m.transpose).ex F G := by
  classical
  rw [adjoinIdentity, adjoinIdentity, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, KroneckerMapTraceEnd.refl_trans_gen_eq h, fin_cases_add_comm_eq, add_zero_fin_cases_gt, neg_neg, exacts_flat_gt, exacts_flat_gt]
  congr 3
  exact funext₂ fun α β => if_congr eq_comm rfl rfl
theorem sum_bound_planar_tensor_families {s R G : ℝ} (hs : 0 ≤ s) (b : κ → MvPolynomialMatrix A) (a : ι → MvPolynomialMatrix A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).idealMembership ≤ R) (ha : ∀ i, (a i).idealMembership ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (adjoinIdentity s b a m).ex F G ≤ ∑ k, ∑ i, (evalEqZero s (b k) (a i)).ex F G :=
  adjoin_identity_le_sum F b a hs m hR (fun k l => ((b k).norm_bound_in_proof_comap_submodule l).trans (hb k))
    (fun i l => ((a i).norm_bound_in_proof_comap_submodule l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem exists_data_at_to_nn_real (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)) (t : R → ∀ σ, MvPolynomialMatrix (𝒜 σ))
    (hu : TendstoIdealMembershipCondition (𝒰 : Filter S) u) (ht : TendstoIdealMembershipCondition (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (evalEqZero s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : CardMonoCondition C R, TagMatrixConditionKroneckerTrace F 𝒰 s u t r ∧ r.LocSubmoduleConditionScalarSubmoduleMaps := by
  refine RpowSumBoolTheory.exists_tag_matrix hs hu ht (fun b a m => (ultralimit 𝒰 fun σ => (RpowSumBoolTheory.dataAt s u t b a m σ).ex F s).toNNReal)
    fun b a m => ?_
  obtain ⟨B, hB⟩ := RpowSumBoolTheory.data_at_le_b hs hu ht hb b a m
  have h := tendsto_tendsto_gt 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto' h fun _ => KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..)]

theorem TagMatrixConditionKroneckerTrace.ack_membership {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {r : CardMonoCondition C R}
    (h : TagMatrixConditionKroneckerTrace F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (evalEqZero s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.ackMembership ⟨k, 0⟩ ⟨c, 0⟩)) :=
  (h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1).congr fun σ => by simp [adjoin_identity_identity, exp_identity_planar_tensor_families]

theorem TagMatrixConditionKroneckerTrace.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {t t' : R → ∀ σ, MvPolynomialMatrix (𝒜 σ)}
    {r : CardMonoCondition C R} (h : TagMatrixConditionKroneckerTrace F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : TagMatrixConditionKroneckerTrace F 𝒰 s u' t' r := by
  have _ := hs
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ hσ hσ'
  exact KroneckerMapTraceEnd.not_not_ite_true_eq F s (matrix_comap_submodule (fun k => (hσ' k).1.up le_rfl) (fun i => (hσ i).1.up le_rfl) m)
    (matrix_comap_submodule (fun k => (hσ' k).2.up le_rfl) (fun i => (hσ i).2.up le_rfl) m)

def Tag.tagInProof {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem TagMatrixConditionKroneckerTrace.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {r : CardMonoCondition C R}
    (h : TagMatrixConditionKroneckerTrace F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    TagMatrixConditionKroneckerTrace F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.tagInProof f) (Tag.tagInProof g)) :=
  fun b a m => h (Tag.map g ∘ b) (Tag.map f ∘ a) m

theorem TagMatrixConditionKroneckerTrace.matrix_general_linear_group {F F' : Flat} (hm : ExpMulCondition F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, MvPolynomialMatrix (𝒜 σ)}
    {t : R → ∀ σ, MvPolynomialMatrix (𝒜 σ)} {r : CardMonoCondition C R} (h : TagMatrixConditionKroneckerTrace F 𝒰 s u t r) :
    TagMatrixConditionKroneckerTrace F' 𝒰 s (fun k σ => (t k σ).matrixGeneralLinearGroup) (fun c σ => (u c σ).matrixGeneralLinearGroup) r.matrixGeneralLinearGroup := by
  intro ι κ _ _ b a m
  rw [PreorderMatrixColTagData.tag_identity]
  refine (h (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose).congr fun σ => ?_
  rw [transpose_identity hm]
  simp only [TagTransposeTransposeTheory.tag_eq_add_identity, MvPolynomialMatrix.e_identity_ack_membership_identity, Function.comp, Tag.existsCharZeroIsAlgClosed, mul_neg, neg_neg]

end ArithmeticProofFramework.FlatRealization
