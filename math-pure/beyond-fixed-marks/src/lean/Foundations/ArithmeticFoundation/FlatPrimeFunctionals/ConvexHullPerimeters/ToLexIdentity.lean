-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.NodeMulSingle

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def toLexIdentity (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem p_identity_to_lex_identity (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) : toLexIdentity p₀ y v = p := by
  rw [toLexIdentity, h]; rfl

open Classical in
theorem prod_identity_to_lex_identity (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    isLeftComapSubmodule y φ S = detIdentityProdCoeSortLoc (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  refine sum_congr rfl fun x' _ => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]

theorem z_x_condition_fam_to_lex_identity (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : InrCondition y φ)
    (S : (∀ v, X v) → ℚ) :
    ZXCondition (FamImpl.famLabelledTensors B (isLeftComapSubmodule y φ S)) (Sum.inl ∘ toLexIdentity p₀ y) (FamImpl.famLabelledTensors B S) y := by
  classical
  rw [prod_identity_to_lex_identity]
  refine ZXCondition.z_x_condition_ker_range (T := FamImpl.famLabelledTensors B S) (Loc.mul (Loc.inl_mem_inr _ fun v _ => ProdCoeSortCondition.det_log (p := y v) ?_)
    (Loc.inl_mem_inr _ fun j _ => ProdCoeSortCondition.det_log (p := .inr j) fun _ _ b b' _ hb => hφ j b b' hb))
  intro a a' b b' ha hb
  refine hq_eq (imp_congr_right fun hvImpl => ?_)
  obtain ⟨p, hp⟩ := Sum.isLeft_iff.1 hvImpl
  rw [hb v rfl, ha v (by rw [Function.comp, p_identity_to_lex_identity p₀ hp, hp])]

theorem loc_eq_det_identity (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', InrCondition y φ ∧ Loc y' (toLexIdentity p₀ y) K' ∧ ∀ S, detIdentityProdCoeSortLoc K S = detIdentityProdCoeSortLoc K' (isLeftComapSubmodule y φ S) := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := hK.prod_identity_prod_coe_sort_loc (univ.image Sum.inr)
  have hr : s.toRight = univ := eq_univ_of_forall fun j => mem_toRight.2 (hs (mem_image_of_mem _ (mem_univ j)))
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    ∏ v, if ¬(y v).isLeft → b v = x₀ v then 1 else 0, fun j x x' h => hk _ _ _ _ _ (fun _ _ => rfl) h,
    Loc.mul (Loc.inl_mem_inr _ fun p _ => ProdCoeSortCondition.det_log (p := p) fun a a' b b' ha hb => ?_)
      (Loc.inl_mem_inr _ fun v _ => ProdCoeSortCondition.det_log (p := toLexIdentity p₀ y v) fun _ _ b b' _ hb => by simp only [hb v rfl]),
    fun S => funext fun a => ?_⟩
  · exact hk _ _ _ _ _ (fun v hvImpl => ha v (Sum.inl_injective hvImpl)) fun v hvImpl => hb v (p_identity_to_lex_identity p₀ hvImpl)
  simp only [detIdentityProdCoeSortLoc, isLeftComapSubmodule, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun v => if (y v).isLeft then x v else x₀ v) (fun b _ hb => ?_) (by simp)]
  · rw [ite_eq_left fun v hvImpl => (ite_eq_left hvImpl).symm, prod_eq_one (s := univ) fun v _ =>
      ite_eq_left fun hvImpl => ite_eq_right hvImpl, mul_one, hK s subset_rfl,
      prod_sum_eq_prod_toLeft_mul_prod_toRight, hr, mul_assoc]
    congr 1
    · exact prod_congr rfl fun p _ => hk _ _ _ _ _ (fun _ _ => rfl) fun v hvImpl => by simp [hvImpl]
    · congr 1
      exact prod_congr rfl fun j _ => hk _ _ _ _ _ (fun v hvImpl => absurd hvImpl Sum.inl_ne_inr) fun _ _ => rfl
  · obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 hb
    by_cases h : (y v).isLeft
    · rw [ite_eq_right fun H => hvImpl (by rw [ite_eq_left h, H v h]), mul_zero]
    · rw [prod_eq_zero (mem_univ v) (ite_eq_right fun H => hvImpl (by rw [ite_eq_right h, H h])), mul_zero, zero_mul]

theorem polynomial_distinct_to_lex_identity (F : TensorValuation P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : FamImpl B Z W V X}
    {y : V → P₀ ⊕ J} (h : ZXCondition (FamImpl.famLabelledTensors B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, InrCondition y φ ∧ isLeftComapSubmodule y φ (T.fderivEqMul u θ) ≠ 0 ∧
      F.val (labelledTensor R y') ≤ F.val (labelledTensor (isLeftComapSubmodule y φ (T.fderivEqMul u θ)) (toLexIdentity p₀ y)) := by
  obtain ⟨-, -, x₀, -⟩ := iff_ne_iff_zero_apply.1 (h.lam_ne_zero (fam_iff.2 h0))
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨f, κ, c, K, hK, h⟩ := h.resolve_left (fam_iff.2 h0)
  obtain ⟨φ, K', hφ, hK', H⟩ := loc_eq_det_identity p₀ hK a₀ x₀
  rw [fam_z_eq_fam] at h
  have hR : R = _ := (congrFun (congrFun h default) default).trans (H _)
  refine ⟨_, _, φ, hφ, fun hz => h0 ?_, (congrArg (fun R => F.val (labelledTensor R y')) hR).trans_le (polynomial_bound_prod_coe_sort_loc F hK' _)⟩
  rw [hR]
  exact (congrArg (detIdentityProdCoeSortLoc K') hz).trans (value_eq_zero_prod_coe_sort_loc _)

theorem elim_eq_single_identity {unitGt : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, SetoidMembership X' X p) → ℚ}
    (hφ : InrCondition (Sum.elim (Sum.inl ∘ unitGt) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ) (S : (∀ v, X v) → ℚ) :
    isLeftComapSubmodule (Sum.elim (Sum.inl ∘ unitGt) y) φ (single_identity_comap_submodule U S) = single_identity_comap_submodule U (isLeftComapSubmodule y (fun j x => φ j (linearIndependentIdentity a₀ x)) S) := by
  classical
  funext x
  simp only [isLeftComapSubmodule, single_identity_comap_submodule, sum_identity_trans, mul_sum]
  rw [sum_eq_single (fun v => x (.inl v)) (fun a _ ha => sum_eq_zero fun b _ => ?_) (by simp)]
  · refine sum_congr rfl fun b _ => ?_
    have e : ∀ j, φ j (linearIndependentIdentity (fun v => x (.inl v)) b) = φ j (linearIndependentIdentity a₀ b) := fun j => hφ j _ _ fun v hvImpl => by
      rcases v with v | v
      exacts [absurd hvImpl Sum.inl_ne_inr, rfl]
    simp only [e, inl_identity_trans, inr_identity_trans, Sum.forall, implies_true, true_and, Sum.elim_inr, mul_ite, mul_zero]
    rw [mul_left_comm]
  · exact ite_eq_right fun h => ha (funext fun v => h (.inl v) rfl)

theorem polynomial_identity_to_lex_identity (F : TensorValuation P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P)
    (y' : V' → P) : F.val (labelledTensor (single_identity_comap_submodule S T) (Sum.elim y y')) = F.val (labelledTensor S y) + F.val (labelledTensor T y') :=
  F.inl_identity_comap_submodule (W := SetoidMembership X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem z_x_condition_distinct (F : TensorValuation P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {unitGt : V' → P₀}
    {T : FamImpl B Z W V X} {y : V → P₀ ⊕ J}
    (h : ZXCondition (FamImpl.famLabelledTensors B R) (Sum.inl ∘ yR) (famTrans (FamImpl.famLabelledTensors B U) T) (Sum.elim (Sum.inl ∘ unitGt) y)) (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ ZXCondition (FamImpl.famLabelledTensors B R') (Sum.inl ∘ toLexIdentity p₀ y) T y ∧
      F.val (labelledTensor R yR) ≤ F.val (labelledTensor U unitGt) + F.val (labelledTensor R' (toLexIdentity p₀ y)) := by
  have h' : ZXCondition (famTrans (FamImpl.famLabelledTensors B U) T) (Sum.elim (Sum.inl ∘ unitGt) y)
      (fun z w => single_identity_comap_submodule U (T z w) : FamImpl B Z W _ _) (Sum.elim (Sum.inl ∘ unitGt) y) :=
    ZXCondition.z_x_condition_y (Equiv.punitProd Z) Prod.snd (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  obtain ⟨u, θ, φ, hφ, hNeInProof, hle⟩ := polynomial_distinct_to_lex_identity F p₀ (h.trans h') h0
  have hc : FamImpl.fderivEqMul (fun z w => single_identity_comap_submodule U (T z w) : FamImpl B Z W _ _) u θ = single_identity_comap_submodule U (T.fderivEqMul u θ) := by
    funext x
    simp only [FamImpl.fderivEqMul, single_identity_comap_submodule, mul_sum, mul_left_comm]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hNeInProof
  rw [hc, elim_eq_single_identity hφ fun v => x₀ (.inl v)] at hNeInProof hle
  have hU : U ≠ 0 := fun hz => hNeInProof (by funext x; simp [single_identity_comap_submodule, hz])
  have hR' : isLeftComapSubmodule y (fun j x => φ j (linearIndependentIdentity (fun v => x₀ (.inl v)) x)) (T.fderivEqMul u θ) ≠ 0 :=
    fun hz => hNeInProof (by funext x; simp [single_identity_comap_submodule, hz])
  refine ⟨_, hR', (z_x_condition_fam_to_lex_identity p₀ (fun j x x' H => hφ j _ _ fun v hvImpl => ?_) _).trans (ZXCondition.fderiv_eq_mul u θ), ?_⟩
  · rcases v with v | v
    exacts [rfl, H v hvImpl]
  · rw [← polynomial_identity_to_lex_identity F hU hR']
    refine hle.trans_eq (congrArg (fun y => F.val (labelledTensor _ y)) (funext fun v => ?_))
    rcases v with v | v <;> rfl

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
