-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.EncardLeB

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section

def mulEqSubmonoid (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def encodeBoundMaskedFourVertexModel (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma encode_bound_eq_s (s : SignType) : mulEqSubmonoid (encodeBoundMaskedFourVertexModel s 0) (encodeBoundMaskedFourVertexModel s 1) = s := by cases s <;> simp [mulEqSubmonoid, encodeBoundMaskedFourVertexModel]

section roleRoleTag
variable {J submoduleMatrixSubmoduleSubmoduleCondition Q N : Type}

structure RoleSubmoduleInlRoleData (role : Q × N → J ⊕ submoduleMatrixSubmoduleSubmoduleCondition) : Prop where
  subInProof : ∀ j, ∃ p, role p = .inl j
  matrixEqAeval : ∀ q t, ∃ n, role (q, n) = .inr t

lemma exists_role_submodule [Fintype J] [Fintype submoduleMatrixSubmoduleSubmoduleCondition] [Fintype Q] [Fintype N] [Nonempty submoduleMatrixSubmoduleSubmoduleCondition] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card submoduleMatrixSubmoduleSubmoduleCondition + n ≤ card N) : ∃ role : Q × N → J ⊕ submoduleMatrixSubmoduleSubmoduleCondition, RoleSubmoduleInlRoleData role := by
  obtain ⟨e⟩ : Nonempty (J ↪ Q × Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h1)
  obtain ⟨f⟩ : Nonempty (submoduleMatrixSubmoduleSubmoduleCondition ⊕ Fin n ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨t₀⟩ := ‹Nonempty submoduleMatrixSubmoduleSubmoduleCondition›
  let evalEqUniv : Q × Fin n → J ⊕ submoduleMatrixSubmoduleSubmoduleCondition := Function.extend e .inl fun _ => .inr t₀
  let item (q : Q) : N → J ⊕ submoduleMatrixSubmoduleSubmoduleCondition := Function.extend f (Sum.elim .inr fun a => evalEqUniv (q, a)) fun _ => .inr t₀
  refine ⟨fun p => item p.1 p.2, fun j => ⟨((e j).1, f (.inr (e j).2)), ?_⟩, fun q t => ⟨f (.inl t), ?_⟩⟩
  · simp only [item, f.injective.extend_apply, Sum.elim_inr, evalEqUniv, Prod.mk.eta, e.injective.extend_apply]
  · simp only [item, f.injective.extend_apply, Sum.elim_inl]

variable {submoduleSubmonoidEnd Kv : Type} {role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)}

def submoduleGetLeftBind (role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)) (tb : (submoduleSubmonoidEnd → F) → Kv → F) (tag : J → submoduleSubmonoidEnd → F) (val : J → Kv → F)
    (p : Q × N × (submoduleSubmonoidEnd ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma deduction_eq_tag [Fintype J] [Fintype Q] (h : RoleSubmoduleInlRoleData role) (tb : (submoduleSubmonoidEnd → F) → Kv → F) (tag : J → submoduleSubmonoidEnd → F)
    (val : J → Kv → F) : ∏ q, deductionImpl (fun p => submoduleGetLeftBind role tb tag val (q, p)) = ∏ j, adjoinEqTop (val j = tb (tag j)) := by
  simp only [deductionImpl, prod_identity]
  refine propext_exacts_eq ⟨fun H j => ?_, fun H q a b e k => ?_⟩
  · obtain ⟨⟨q, a⟩, ha⟩ := h.subInProof j
    obtain ⟨b, hb⟩ := h.matrixEqAeval q (tag j)
    funext k
    simpa [submoduleGetLeftBind, ha, hb] using H q a b (fun k => by simp [submoduleGetLeftBind, ha, hb]) k
  · have key : ∀ a, submoduleGetLeftBind role tb tag val (q, a, .inr k) = tb (fun k => submoduleGetLeftBind role tb tag val (q, a, .inl k)) k := by
      intro a
      simp only [submoduleGetLeftBind]
      cases role (q, a) <;> simp [H]
    rw [key, key, funext e]

lemma submodule_gt_role_tag {ι : Type} [Nonempty ι] (tb : (submoduleSubmonoidEnd → F) → Kv → F) {tag : (ι → F) → J → submoduleSubmonoidEnd → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, CompCondition (tag · j k)) (h2 : ∀ j k, CompCondition (val · j k)) (p : Q × N × (submoduleSubmonoidEnd ⊕ Kv)) :
    CompCondition fun x => submoduleGetLeftBind role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [submoduleGetLeftBind]
  cases role (q, n) with
  | inl j => cases k with
    | inl k => exact h1 j k
    | inr k => exact h2 j k
  | inr t => exact CompCondition.const _
end roleRoleTag

section inlGt
variable {J submoduleValuationCondition submoduleSubmonoidEnd : Type} [Fintype J] {i d : ℕ}

abbrev RoleInProof (J : Type) (i d : ℕ) := Unit ⊕ J × (SnocLast i d ⊕ Fin 2)

def submoduleRoleTag (u : SnocLast i d ⊕ Fin 2 → F) : SubmoduleAddMonoidAlgebraFrame := submoduleEncardLeB (fun a => u (.inl a)) * (mulEqSubmonoid (u (.inr 0)) (u (.inr 1)) : SubmoduleAddMonoidAlgebraFrame)

def inlGt (y : (J × submoduleValuationCondition) ⊕ RoleInProof J i d → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (y (.inr (.inl ())) = 0) * ∏ j, submoduleRoleTag fun a => y (.inr (.inr (j, a)))

lemma submodule_gt_inl_gt [V : Val] (hV : ∀ j ≤ i, V.SrcCompatAevalIffTgtData j (powEqHasAntidiagonal d)) :
    HasSubmoduleBound (1 + card J * ((i + 1) * 1 + 1)) (inlGt (J := J) (submoduleValuationCondition := submoduleValuationCondition) (i := i) (d := d)) := by
  have hvImpl : ∀ a : (J × submoduleValuationCondition) ⊕ RoleInProof J i d, CompCondition fun y : (J × submoduleValuationCondition) ⊕ RoleInProof J i d → F => y a := CompCondition.exists_arithmetic_abelian_heights
  refine (HasSubmoduleBound.ack_membership (hvImpl (.inr (.inl ()))) (hvImpl (.inr (.inl ()))) (hvImpl (.inr (.inl ()))) fun a _ _ => a = 0).mul
    (submodule_gt_prod fun j => HasSubmoduleBound.mul ?_ ?_)
  · exact submodule_in_proof_arg_comp (submodule_gt_prod fun l : Fin (i + 1) => HasSubmoduleBound.matrix_eq_aeval (hV l (Nat.lt_succ_iff.1 l.2))
      fun t => hvImpl (.inr (.inr (j, .inl (l, t))))) (by simp)
  · exact HasSubmoduleBound.val (hvImpl (.inr (.inr (j, .inr 0)))) (hvImpl (.inr (.inr (j, .inr 1)))) (hvImpl (.inr (.inl ())))
      fun a b _ => (mulEqSubmonoid a b : SubmoduleAddMonoidAlgebraFrame)

lemma submodule_le_pow_role_tag {D : ℕ} (hD : 2 ^ d ≤ D) (u : SnocLast i d ⊕ Fin 2 → F) : idealEqLog D (submoduleRoleTag u) ≤ 2 ^ (i + 1) :=
  calc _ ≤ _ := mul_le_card
    _ ≤ (2 : ℝ) ^ (i + 1) * 1 := mul_le_mul (submodule_le_pow_encard_le_b hD _) (SignTypeExactsCondition.coe _).filter_le_b (value_nonneg _ _) (by positivity)
    _ = _ := mul_one _

lemma inl_gt_le_card {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × submoduleValuationCondition) ⊕ RoleInProof J i d → F) :
    idealEqLog D (inlGt y) ≤ 2 ^ (card J * (i + 1)) :=
  calc _ ≤ _ := mul_le_card
    _ ≤ 1 * ∏ _j : J, (2 : ℝ) ^ (i + 1) := mul_le_mul (one_bound_add_monoid_algebra_sign_type _) ((prod_bound _ _).trans
        (prod_le_prod₀ (fun _ _ => value_nonneg _ _) fun _ _ => submodule_le_pow_role_tag hD _)) (value_nonneg _ _) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]

lemma inl_gt_role_tag (y : (J × submoduleValuationCondition) ⊕ RoleInProof J i d → F) : CoeffSupportCondition 0 (i + 1) (inlGt y) :=
  (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (CoeffSupportCondition.inl_mem_inr fun _ _ => (submodule_in_proof_encard_le_b _).mul (SignTypeExactsCondition.coe _).ep_impl)

def subRoleTag (e : submoduleValuationCondition ⊕ SnocLast i d ↪ submoduleSubmonoidEnd) (y : (J × submoduleValuationCondition) ⊕ RoleInProof J i d → F) (j : J) : submoduleSubmonoidEnd → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def mvPolynomialEqAevalRoleTag (e : submoduleValuationCondition ⊕ SnocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleValuationCondition → F) → (SnocLast i d → F) → SignType) (t : submoduleSubmonoidEnd → F) : Fin 2 → F :=
  encodeBoundMaskedFourVertexModel (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma injective_extend_apply (e : submoduleValuationCondition ⊕ SnocLast i d ↪ submoduleSubmonoidEnd) (j : J) (k : submoduleSubmonoidEnd) : CompCondition (subRoleTag e · j k) := by
  by_cases h : ∃ a, e a = k
  · obtain ⟨a, rfl⟩ := h
    simp only [subRoleTag, e.injective.extend_apply]
    cases a <;> exact CompCondition.exists_arithmetic_abelian_heights _
  · simp only [subRoleTag, Function.extend_apply' _ _ _ h]
    exact CompCondition.const _

omit [Fintype J] in
lemma encode_bound_identity_role_tag (e : submoduleValuationCondition ⊕ SnocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleValuationCondition → F) → (SnocLast i d → F) → SignType)
    (y : (J × submoduleValuationCondition) ⊕ RoleInProof J i d → F) (j : J) :
    mvPolynomialEqAevalRoleTag e β (subRoleTag e y j) = encodeBoundMaskedFourVertexModel (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp only [mvPolynomialEqAevalRoleTag, subRoleTag, e.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]

lemma submodule_identity_role_tag (β : (SnocLast i d → F) → SignType) :
    ∑ u : SnocLast i d ⊕ Fin 2 → F, submoduleRoleTag u * adjoinEqTop ((fun k => u (.inr k)) = encodeBoundMaskedFourVertexModel (β fun a => u (.inl a))) =
      ∑ φ, submoduleEncardLeB φ * (β φ : SubmoduleAddMonoidAlgebraFrame) := by
  rw [inl_eq_sum]
  refine sum_congr rfl fun φ _ => ?_
  simp only [submoduleRoleTag, Sum.elim_inl, Sum.elim_inr, mul_comm _ (adjoinEqTop _)]
  rw [sum_identity_bool (encodeBoundMaskedFourVertexModel (β φ)) fun v => submoduleEncardLeB φ * (mulEqSubmonoid (v 0) (v 1) : SubmoduleAddMonoidAlgebraFrame), encode_bound_eq_s]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)}

def rangeBiUnion (role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)) (e : submoduleValuationCondition ⊕ SnocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleValuationCondition → F) → (SnocLast i d → F) → SignType)
    (y : (J × submoduleValuationCondition) ⊕ RoleInProof J i d → F) : Q × N × (submoduleSubmonoidEnd ⊕ Fin 2) → F :=
  submoduleGetLeftBind role (mvPolynomialEqAevalRoleTag e β) (subRoleTag e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma inl_gt_eq_submodule (h : RoleSubmoduleInlRoleData role) (e : submoduleValuationCondition ⊕ SnocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleValuationCondition → F) → (SnocLast i d → F) → SignType) (x : J × submoduleValuationCondition → F) :
    ∑ u : RoleInProof J i d → F, inlGt (Sum.elim x u) * ∏ q, deductionImpl (fun p => rangeBiUnion role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, submoduleEncardLeB φ * (β (fun k => x (j, k)) φ : SubmoduleAddMonoidAlgebraFrame) := by
  simp only [rangeBiUnion, deduction_eq_tag h, encode_bound_identity_role_tag, inlGt, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← prod_mul_distrib,
    ← submodule_identity_role_tag]
  rw [inl_eq_sum, ← sum_identity_cond_false, ← sum_identity_tactic_sign_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, ← sum_mul]
  rw [sum_identity_unit (Q := fun a : Unit → F => a () = 0) (p := True) (fun _ _ => trivial)
    fun _ => ⟨0, rfl, fun a ha => funext fun _ => ha⟩, one_identity_convex_hull_perimeters, one_mul]
end inlGt

lemma prod_le_pow_role_tag {T D n : ℕ} {f : BinaryVector T → SubmoduleAddMonoidAlgebraFrame} (h : ∀ g, idealEqLog D (f g) ≤ 2 ^ n) : idealEqLog D (∏ g, f g) ≤ 2 ^ (n * 2 ^ T) :=
  calc _ ≤ _ := prod_bound _ _
    _ ≤ ∏ _g : BinaryVector T, (2 : ℝ) ^ n := prod_le_prod₀ (fun _ _ => value_nonneg _ _) fun g _ => h g
    _ = _ := by simp [← pow_mul]

lemma log_bound {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have l : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right two_pos (by omega)
  rw [e, mul_left_comm] at h
  omega

theorem pre [V : Val] {frameInProof : Frame} {T i c h D₁ m d k W : ℕ} {J submoduleValuationCondition : Type} [Fintype J] [Fintype submoduleValuationCondition]
    {E : (submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} (hE : ∀ x, idealEqLog D₁ (E x) ≤ 2 ^ m ∧ CoeffSupportCondition 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ frameInProof.D) (hV : ∀ j ≤ i, V.SrcCompatAevalIffTgtData j (powEqHasAntidiagonal d)) (h3 : card submoduleValuationCondition + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : frameInProof.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + frameInProof.s ≤ h) :
    SubmoduleOwnBoth frameInProof i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (submodulePrImpl (T := T) (J := J) E)
      (submoduleBoxEmpty (Q := Fin W) (J := Fin (2 ^ (2 * k))) (submoduleSubmonoidEnd := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => exists_sign_type_submodule h0 (hE x).1 (hE x).2 h1
  obtain ⟨e⟩ : Nonempty (submoduleValuationCondition ⊕ SnocLast i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r1, r2⟩ := log_bound (k := k) (by omega) h4
  obtain ⟨role, hr⟩ := exists_role_submodule (J := J) (submoduleMatrixSubmoduleSubmoduleCondition := Fin (k - 2) → F) (Q := Fin W) (N := Fin (2 ^ (2 * k)))
    (n := 2 ^ (2 * k - 1)) (by simpa using r1) (by simpa using r2)
  have hik : i + 2 ≤ k := by nlinarith [Nat.zero_le (i * d), Nat.zero_le (card submoduleValuationCondition)]
  have hA : card (RoleInProof J i d) ≤ card J * k + 1 := by
    have : card J * ((i + 1) * (d + 1) + 2) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hn : ∀ x : BinaryVector T → (J × submoduleValuationCondition) ⊕ RoleInProof J i d → F, idealEqLog frameInProof.D (∏ g, inlGt (x g)) ≤ 2 ^ (card J * k * 2 ^ T) :=
    fun x => prod_le_pow_role_tag fun g => (inl_gt_le_card h2 _).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
  have he : ∀ x : BinaryVector T → (J × submoduleValuationCondition) ⊕ RoleInProof J i d → F, CoeffSupportCondition 0 (i + 1) (∏ g, inlGt (x g)) :=
    fun x => CoeffSupportCondition.inl_mem_inr fun g _ => inl_gt_role_tag _
  have hs : ∀ x : BinaryVector T → Fin W × Fin (2 ^ (2 * k)) × (Fin (k - 2) ⊕ Fin 2) → F, SignTypeExactsCondition (submoduleBoxEmpty x) :=
    fun x => SignTypeExactsCondition.inl_mem_inr fun g => SignTypeExactsCondition.inl_mem_inr fun q => SignTypeExactsCondition.adjoin_eq_top _
  refine ⟨RoleInProof J i d, inferInstance, fun x => ∏ g, inlGt (x g), rangeBiUnion role e β, hA, ?_, fun x => ⟨hn x, he x⟩,
    submodule_gt_role_tag _ (injective_extend_apply e) fun j t => CompCondition.exists_arithmetic_abelian_heights _, fun h' => ?_⟩
  · refine (StarCastGtCondition.det_log (submodule_gt_inl_gt hV)).mono ?_ le_rfl fun _ _ => rfl
    have : card J * ((i + 1) * 1 + 1) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 10 * (card J * k + 1)
    omega
  refine SubmoduleSpanConditionNormFlags.aeval_eq_eval (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_)
    (fun z _ _ => CoeffSupportCondition.mpr_in_proof fun u _ => (he _).mul (hs _).ep_impl) (fun z _ _ => ?_) hc
  · simp only [submoduleBoxEmpty, ← prod_mul_distrib]
    rw [sum_identity_cond_false fun g u => inlGt (Sum.elim (z g) u) * ∏ q, deductionImpl fun p => rangeBiUnion role e β (Sum.elim (z g) u) (q, p)]
    simp only [inl_gt_eq_submodule hr]
    exact MatrixFinsuppCondition.inl_mem_inr fun g _ => MatrixFinsuppCondition.inl_mem_inr fun j _ => hβ _
  · have hu : (card (BinaryVector T → RoleInProof J i d → F) : ℝ) ≤ 2 ^ ((card J * k + 1) * 2 ^ T) := by
      have : card (BinaryVector T → RoleInProof J i d → F) = 2 ^ (card (RoleInProof J i d) * 2 ^ T) := by
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      rw [this]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hA)
    calc _ ≤ _ := sum_bound_sum_product_formulas _ _
      _ ≤ ∑ _u : BinaryVector T → RoleInProof J i d → F, (2 : ℝ) ^ (card J * k * 2 ^ T) * 1 := sum_le_sum fun u _ =>
          mul_le_card.trans (mul_le_mul (hn _) (hs _).filter_le_b (value_nonneg _ _) (by positivity))
      _ ≤ 2 ^ ((card J * k + 1) * 2 ^ T) * 2 ^ (card J * k * 2 ^ T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          gcongr
      _ ≤ _ := by
          rw [← pow_add, ← add_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))

end
end ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory
