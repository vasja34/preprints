-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.ComapSubmodule
public import ArithmeticFoundation.TensorValuations.LabelledTensors.ProdCoeSortLoc

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def linearIndependentIdentity (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, SetoidMembership X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem inl_identity_trans (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : linearIndependentIdentity a b (.inl v) = a v := rfl
@[simp] theorem inr_identity_trans (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : linearIndependentIdentity a b (.inr v) = b v := rfl

def equivSumPiEquivProdPi (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, SetoidMembership X X' p where
  toFun a := linearIndependentIdentity a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem sum_identity_trans {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, SetoidMembership X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (linearIndependentIdentity a b) := by
  rw [← (equivSumPiEquivProdPi X X').sum_comp, Fintype.sum_prod_type]; rfl

def single_identity_comap_submodule (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, SetoidMembership X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def famTrans (S : FamImpl B Z W V X) (T : FamImpl B Z' W' V' X') : FamImpl B (Z × Z') (W × W') (V ⊕ V') (SetoidMembership X X') :=
  fun z w => single_identity_comap_submodule (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem iff_ne_iff_zero_apply {T : FamImpl B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [Function.ne_iff, Pi.zero_apply]

theorem single_identity_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : single_identity_comap_submodule S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨linearIndependentIdentity a b, mul_ne_zero ha hb⟩

theorem fam_ne_zero {S : FamImpl B Z W V X} {T : FamImpl B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) : famTrans S T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := iff_ne_iff_zero_apply.1 hS
  obtain ⟨z', w', b, hb⟩ := iff_ne_iff_zero_apply.1 hT
  exact iff_ne_iff_zero_apply.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), linearIndependentIdentity a b, mul_ne_zero ha hb⟩

theorem fam_iff {T : (∀ v, X v) → ℚ} : FamImpl.famLabelledTensors B T ≠ 0 ↔ T ≠ 0 := by
  rw [iff_ne_iff_zero_apply, Function.ne_iff]
  exact ⟨fun ⟨_, _, x, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨default, default, x, h⟩⟩

theorem value_eq_zero_trans : FamImpl.famLabelledTensors B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def famZ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : FamImpl B Z W V X) :
    FamImpl B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem fam_z_trans (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : FamImpl B Z W V X) :
    (famZ f κ c T).MatrixTranslateIsSymmPhaseCases T := ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem loc_iff {S : FamImpl B Z'' W' V X} {T : FamImpl B Z W V X} : S.MatrixTranslateIsSymmPhaseCases T ↔ ∃ f κ c, S = famZ f κ c T :=
  ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext fun z => funext fun w => funext (h z w)⟩,
    fun ⟨f, κ, c, h⟩ => h ▸ fam_z_trans f κ c T⟩

omit [Fintype Z''] in
theorem fam_z_identity_trans (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ) (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : FamImpl B Z W V X) :
    famZ f' κ' c' (famZ f κ c T) = famZ (fun b z => f' b (f b z)) (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  classical
  funext kTrans w'' x
  have pull : ∀ (p : Prop) [Decidable p] (H : (B → Z) → ℚ),
      (if p then ∑ z, H z else 0) = ∑ z, if p then H z else 0 := fun p _ H => by split_ifs <;> simp
  simp only [famZ, mul_sum, pull]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => f b (z b)) (fun z' _ hz => ?_) (by simp)]
  · simp only [implies_true, ite_true, prod_mul_distrib, mul_assoc]
  · have : ¬∀ b, f b (z b) = z' b := fun h => hz (funext h).symm
    simp [this]

omit [Fintype Z''] in
theorem fam_z_eq_prod (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : FamImpl B Z W V X) (z w x) :
    famZ (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  classical
  simp only [famZ, Equiv.symm_apply_eq, ← funext_iff]
  simp

omit [Fintype Z''] in
theorem fam_z_identity (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (S T : FamImpl B Z W V X) :
    famZ f κ c (S + T) = famZ f κ c S + famZ f κ c T := by
  funext z w x
  simp only [famZ, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem fam_z_eq_zero (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    famZ f κ c (0 : FamImpl B Z W V X) = 0 := by
  funext z w x; simp [famZ]

theorem fam_z_eq_fam (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ) (T : FamImpl B Z W V X) :
    famZ f κ c T = FamImpl.famLabelledTensors B (T.fderivEqMul (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z w x; simp [famZ, FamImpl.famLabelledTensors, FamImpl.fderivEqMul]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)]

def kerRange (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : FamImpl B Z W V X) : FamImpl B Z W V'' X'' := fun z w => detIdentityProdCoeSortLoc K (T z w)

omit [Fintype Z''] in
theorem fam_z_eq_ker_range (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : FamImpl B Z W V X) :
    famZ f κ c (kerRange K T) = kerRange K (famZ f κ c T) := by
  funext z w x
  simp only [famZ, kerRange, detIdentityProdCoeSortLoc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact sum_congr rfl fun _ _ => by ring
  · simp

def ZXCondition (S : FamImpl B Z'' W' V'' X'') (y' : V'' → P) (T : FamImpl B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = kerRange K (famZ f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem ker_range_eq_zero (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : kerRange K (0 : FamImpl B Z W V X) = 0 :=
  funext fun _ => funext fun _ => value_eq_zero_prod_coe_sort_loc K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem ker_range_identity (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : FamImpl B Z W V X) :
    kerRange K (S + T) = kerRange K S + kerRange K T :=
  funext fun _ => funext fun _ => det_identity_identity_prod_coe_sort_loc K _ _

omit [Fintype Z''] in
theorem fam_eq_fam_z {U : FamImpl B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : FamImpl B Z W V X) : famTrans U (famZ f κ c T) = famZ (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (famTrans U T) := by
  classical
  funext z w x
  simp only [famTrans, single_identity_comap_submodule, famZ, mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') (fun _ => Z)).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun z₀ _ => ?_
  rw [sum_eq_single (fun b => (z b).1) (fun z' _ hz => ?_) (by simp)]
  · simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff, true_and]
    split_ifs <;> ring
  · refine ite_eq_right fun h => hz (funext fun b => ?_)
    exact congrArg Prod.fst (h b)

open Classical in
theorem single_identity_eq_x (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    single_identity_comap_submodule U (detIdentityProdCoeSortLoc K T) = detIdentityProdCoeSortLoc (fun (a : ∀ p, SetoidMembership X' X'' p) (b : ∀ p, SetoidMembership X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K (fun v => a (.inr v)) fun v => b (.inr v))
      (single_identity_comap_submodule U T) := by
  funext a
  simp only [single_identity_comap_submodule, detIdentityProdCoeSortLoc, sum_identity_trans, inl_identity_trans, inr_identity_trans, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (fun v => a (.inl v)) (fun x _ hx => by simp [show (fun v => x v) ≠ _ from hx]) (by simp)]
  simp [mul_left_comm]

namespace ZXCondition
variable {S : FamImpl B Z'' W'' V'' X''} {T : FamImpl B Z W V X} {U : FamImpl B Z' W' V' X'} {y'' : V'' → P} {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem aeval_iff : ZXCondition (0 : FamImpl B Z'' W'' V'' X'') y'' T y := Or.inl rfl

theorem lam_ne_zero (h : ZXCondition S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain h | ⟨f, κ, c, K, -, h⟩ := h
  · exact h0 h
  · exact h0 (by rw [h, fam_z_eq_zero, ker_range_eq_zero])

theorem trans (h : ZXCondition S y'' T y) (h' : ZXCondition T y U y') : ZXCondition S y'' U y' := by
  by_cases h0 : S = 0
  · exact Or.inl h0
  have hT := h.lam_ne_zero h0
  obtain ⟨-, -, x₀, -⟩ := iff_ne_iff_zero_apply.1 hT
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  obtain ⟨f', κ', c', K', hK', rfl⟩ := h'.resolve_left hT
  rw [fam_z_eq_ker_range, fam_z_identity_trans]
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, funext fun z => funext fun w => det_identity_identity ..⟩

theorem z_x_condition_y_trans (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      detIdentityProdCoeSortLoc K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : ZXCondition S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, ?_⟩
  funext z w x
  simp only [h, kerRange, detIdentityProdCoeSortLoc, fam_z_eq_prod, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem z_x_condition_y (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : ProdCoeSortConditionProdCoeSortLoc y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : ZXCondition S y'' T y := by
  classical
  refine z_x_condition_y_trans (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => ?_
  simp [h, detIdentityProdCoeSortLoc]

theorem z_x_condition_ker_range {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : ZXCondition (kerRange K T) y'' T y :=
  z_x_condition_y_trans (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) hK fun _ _ _ => by simp [kerRange]

theorem z_x_condition_labelled_tensors {S : FamImpl B Z'' W'' V X} (h : S.MatrixTranslateIsSymmPhaseCases T) : ZXCondition S y T y := by
  classical
  obtain ⟨f, κ, c, rfl⟩ := loc_iff.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v _ _ h => h v rfl, ?_⟩
  funext z w x
  simp [kerRange, detIdentityProdCoeSortLoc]

theorem z_x_condition_trans {Y : V → Type} {S : FamImpl B Z W V Y} (h : S.MeasureSubgroupEquivCondition T) : ZXCondition S y T y := by
  obtain ⟨L, h⟩ := h
  have : S = kerRange (fun a b => ∏ v, L v (a v) (b v)) T := funext fun z => funext fun w => funext (h z w)
  exact this ▸ z_x_condition_ker_range (Loc.inl_gt_eq_to_x y L)

theorem z_x_condition_fam_labelled_tensors {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : ArithmeticProofFramework.IsRationalTensorRestriction S T) :
    ZXCondition (FamImpl.famLabelledTensors B S) y (FamImpl.famLabelledTensors B T) y :=
  let ⟨L, h⟩ := h; z_x_condition_trans ⟨L, fun _ _ => h⟩

theorem fderiv_eq_mul (u : B → Z → W) (θ : B → Z → ℚ) : ZXCondition (FamImpl.famLabelledTensors B (T.fderivEqMul u θ)) y T y :=
  z_x_condition_labelled_tensors (loc_iff.2 ⟨_, _, _, (fam_z_eq_fam (fun _ _ => ()) (fun b z _ => u b z) (fun b z _ => θ b z) T).symm⟩)

theorem s_eq_zx_condition {T' : FamImpl B Z W V X} (h : ZXCondition S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ ZXCondition R y'' T y ∧ ZXCondition R' y'' T' y := by
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, 0, by simp, aeval_iff, aeval_iff⟩
  · exact ⟨_, _, by rw [fam_z_identity, ker_range_identity], Or.inr ⟨f, κ, c, K, hK, rfl⟩, Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem mul_eq_support_trans {ι : Type} (s : Finset ι) {T : ι → FamImpl B Z W V X} (h : ZXCondition S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → FamImpl B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, ZXCondition (R i) y'' (T i) y := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, by simp, fun _ => aeval_iff⟩
  refine ⟨fun i => kerRange K (famZ f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => simp [fam_z_eq_zero, ker_range_eq_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, fam_z_identity, ker_range_identity, ih]

theorem z_x_condition_fam_trans (h : ZXCondition S y'' T y) : ZXCondition (famTrans U S) (Sum.elim y' y'') (famTrans U T) (Sum.elim y' y) := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact Or.inl (by funext z w x; simp [famTrans, single_identity_comap_submodule])
  have l : ∀ {E : Type} {Y : E → Type} (w : E → P), ProdCoeSortConditionProdCoeSortLoc (Sum.elim y' w) y'
      fun (a : ∀ p, SetoidMembership X' Y p) v => a (.inl v) := fun w v a a' H => H (.inl v) rfl
  have r : ∀ {E : Type} {Y : E → Type} (w : E → P), ProdCoeSortConditionProdCoeSortLoc (Sum.elim y' w) w
      fun (a : ∀ p, SetoidMembership X' Y p) v => a (.inr v) := fun w v a a' H => H (.inr v) rfl
  refine Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v _ _ h => h v rfl).loc_gt_prod_coe_sort_loc (l y) (l y'')).mul
    (hK.loc_gt_prod_coe_sort_loc (r y) (r y'')), Eq.trans ?_ (congrArg _ (fam_eq_fam_z f κ c T))⟩
  funext z w
  exact single_identity_eq_x ..

theorem z_x_condition_fam_zx_condition : ZXCondition (famTrans T U) (Sum.elim y y') (famTrans U T) (Sum.elim y' y) :=
  z_x_condition_y (.prodComm ..) Prod.swap (g := fun a => linearIndependentIdentity (fun v => a (.inr v)) fun v => a (.inl v))
    (fun v a a' H => by rcases v with v | v; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm ..

theorem z_x_condition_fam [Fintype W'] (h : ZXCondition S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : ZXCondition (famTrans S U) (Sum.elim y'' y') (famTrans T U) (Sum.elim y y') :=
  z_x_condition_fam_zx_condition.trans (h.z_x_condition_fam_trans.trans z_x_condition_fam_zx_condition)

end ZXCondition

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
