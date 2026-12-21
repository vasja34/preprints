-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.RangeIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem z_x_condition_fam_node_bound (T : FamImpl B Z W V X) (y : V → P) (n m : ℕ) :
    ZXCondition (famTrans (T.finrankEqSubmodule n) (T.finrankEqSubmodule m)) (Sum.elim y y) (T.finrankEqSubmodule (n + m)) y :=
  (z_x_condition_fam_lim_default ..).trans <| ZXCondition.z_x_condition_y (Fin.appendEquiv n m) (fun w => Fin.append w.1 w.2)
    (ProdCoeSortConditionProdCoeSortLoc.key_mv_polynomial (h := id) (fun _ => rfl) fun v (a : (Fin n → X v) × (Fin m → X v)) => Fin.append a.1 a.2)
    fun z w x => by
      simp only [FamImpl.kroneckerMapEqTrace, tensorKroneckerProduct, FamImpl.finrankEqSubmodule, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, id]

theorem z_x_condition_node_bound (T : FamImpl B Z W V X) (y : V → P) : ZXCondition T y (T.finrankEqSubmodule 1) y :=
  ZXCondition.z_x_condition_y (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w)
    (ProdCoeSortConditionProdCoeSortLoc.key_mv_polynomial (h := id) (fun _ => rfl) fun v (a : X v) (_ : Fin 1) => a) fun z w x => by simp [FamImpl.finrankEqSubmodule]

theorem value_ne_zero_node_gt_add {T : FamImpl B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.finrankEqSubmodule n ≠ 0 :=
  value_ne_zero_lim_default (T := fun _ => T) fun _ => h0

variable {P₀ : Type} {F : TensorValuation P₀} (hG0Impl : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include hG0Impl hG

theorem inl_le_s {J : Type} [Fintype J] (p₀ : P₀) {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → InrCondition y φ → isLeftComapSubmodule y φ ((T.finrankEqSubmodule n).fderivEqMul u θ) ≠ 0 →
      F.val (labelledTensor (isLeftComapSubmodule y φ ((T.finrankEqSubmodule n).fderivEqMul u θ)) (toLexIdentity p₀ y)) ≤ n * s) :
    ∃ ψ : FamNodeData (P₀ ⊕ J) B G, ψ.StrictDerivationCondition F id Sum.inl ∧ ψ.val T y ≤ s := by
  let o : ℕ → FamIsClosedIInterData (P₀ ⊕ J) B × ℝ := fun n => (⟨_, _, _, _, T.finrankEqSubmodule n, y⟩, n * s)
  have b : PosMatrixSubData F (Set.range o) := by
    refine ⟨⟨o 0, ⟨0, rfl⟩, value_ne_zero_node_gt_add h0 0, by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨o (n + m), ⟨_, rfl⟩, z_x_condition_fam_node_bound T y n m, by simp [o, add_mul]⟩
    · rintro _ ⟨n, rfl⟩ R hR H
      rcases n.eq_zero_or_pos with rfl | hn
      · have e : ZXCondition (T.finrankEqSubmodule 0) y (submoduleMemSubring B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          ZXCondition.z_x_condition_y (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
            simp [FamImpl.finrankEqSubmodule, submoduleMemSubring, FamImpl.famLabelledTensors]
        obtain ⟨u, θ, φ, -, -, hle⟩ := polynomial_distinct_to_lex_identity F p₀ (ZXCondition.trans H e) hR
        rw [F.const (V := Empty) _ _ fun v => v.elim] at hle
        exact hle.trans_eq (by simp [o])
      · obtain ⟨u, θ, φ, hφ, hNeInProof, hle⟩ := polynomial_distinct_to_lex_identity F p₀ H hR
        exact hle.trans (h n u θ φ hn hφ hNeInProof)
  obtain ⟨ψ, hψ, hb⟩ := intermediate_field_eq_algebra_map p₀ hG0Impl hG b
  exact ⟨ψ, hψ, (value_nonneg_le ψ (z_x_condition_node_bound T y)).trans ((hb _ ⟨1, rfl⟩ (value_ne_zero_node_gt_add h0 1)).trans_eq (by simp [o]))⟩

omit hG0Impl hG in
theorem inl_eq_s (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    isLeftComapSubmodule (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [isLeftComapSubmodule, sum_eq_single x (fun x' _ hx => ite_eq_right fun h => hx (funext fun v => h v rfl)) (by simp)]
  simp

omit hG0Impl hG in
theorem z_x_condition_gt_elim {M' : Type} [Fintype M] [Fintype M'] (T : FamImpl B Z W V X) (y : V → P) (node : A → B)
    (pos : A → P) (n m : ℕ) (ArithmeticActionDenCondition : B → Finset M) (finiteSetNodeMulSingle : B → Finset M') :
    ZXCondition (famTrans ((T.finrankEqSubmodule n).famSetoidMembership node ArithmeticActionDenCondition) ((T.finrankEqSubmodule m).famSetoidMembership node finiteSetNodeMulSingle)) (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.finrankEqSubmodule (n + m)).famSetoidMembership node fun b => ArithmeticActionDenCondition b ×ˢ finiteSetNodeMulSingle b) (Sum.elim y pos) := by
  refine ((node_lab ..).z_x_condition_fam.trans (node_lab ..).z_x_condition_fam_trans).trans (ZXCondition.trans ?_ (lab_node ..))
  refine ZXCondition.trans ?_ ((z_x_condition_fam_node_bound T y n m).z_x_condition_fam.trans
    ((z_x_condition_fam_lim_default ..).trans (lab_gt_pos node pos ArithmeticActionDenCondition finiteSetNodeMulSingle).2).z_x_condition_fam_trans)
  refine ZXCondition.z_x_condition_y (Equiv.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
    (g := fun a => linearIndependentIdentity (linearIndependentIdentity (fun v => a (.inl (.inl v))) fun v => a (.inr (.inl v)))
      (linearIndependentIdentity (fun v => a (.inl (.inr v))) fun v => a (.inr (.inr v)))) (fun v a a' H => ?_)
    fun _ _ _ => mul_mul_mul_comm ..
  rcases v with (v | v) | v | v
  exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr (.inr v)) rfl]

theorem node_bound [Nonempty V] {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, NodePolynomialCondition F (T.finrankEqSubmodule n) y node pos (n * s) r) :
    ∃ ψ : FamNodeData P₀ B G, ψ.StrictDerivationCondition F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  let y' : V ⊕ A → P₀ ⊕ Empty := Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)
  have hy : y' = Sum.inl ∘ Sum.elim y pos := (Sum.comp_elim ..).symm
  let o : ∀ (n : ℕ) (M : Type) [Fintype M] (ArithmeticActionDenCondition : B → Finset M), FamIsClosedIInterData (P₀ ⊕ Empty) B × ℝ := fun n M _ ArithmeticActionDenCondition =>
    (⟨_, _, _, _, (T.finrankEqSubmodule n).famSetoidMembership node ArithmeticActionDenCondition, y'⟩, n * s + ∑ b, r b * Real.log (ArithmeticActionDenCondition b).card)
  have ne : ∀ (n : ℕ) {M : Type} [Fintype M] {ArithmeticActionDenCondition : B → Finset M}, (∀ b, (ArithmeticActionDenCondition b).Nonempty) →
      (T.finrankEqSubmodule n).famSetoidMembership node ArithmeticActionDenCondition ≠ 0 := fun n M _ ArithmeticActionDenCondition hM =>
    (lab_node _ node ArithmeticActionDenCondition y').lam_ne_zero (fam_ne_zero (value_ne_zero_node_gt_add h0 n) (lab_ne_zero node hM))
  have b : PosMatrixSubData F {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M) (ArithmeticActionDenCondition : B → Finset M),
      (∀ b, (ArithmeticActionDenCondition b).Nonempty) ∧ w = o n M ArithmeticActionDenCondition} := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩, ne 0 fun _ => univ_nonempty,
      by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, ArithmeticActionDenCondition, hM, rfl⟩ _ ⟨m, M', _, finiteSetNodeMulSingle, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => ArithmeticActionDenCondition b ×ˢ finiteSetNodeMulSingle b,
        fun b => (hM b).product (hM' b), rfl⟩,
        z_x_condition_gt_elim T _ node _ n m ArithmeticActionDenCondition finiteSetNodeMulSingle, le_of_eq ?_⟩
      have e : ∀ b, Real.log (ArithmeticActionDenCondition b ×ˢ finiteSetNodeMulSingle b).card = Real.log (ArithmeticActionDenCondition b).card + Real.log (finiteSetNodeMulSingle b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (hM b).card_pos.ne')
          (Nat.cast_ne_zero.2 (hM' b).card_pos.ne')]
      simp only [o, e, mul_add, sum_add_distrib, Nat.cast_add]
      ring
    · rintro _ ⟨n, M, _, ArithmeticActionDenCondition, hM, rfl⟩ R hR H
      have H' : ZXCondition (FamImpl.famLabelledTensors B R.T) (Sum.inl ∘ R.y) ((T.finrankEqSubmodule n).famSetoidMembership node ArithmeticActionDenCondition) y' := H
      rw [hy] at H'
      obtain ⟨u, θ, φ, -, hNeInProof, hle⟩ := polynomial_distinct_to_lex_identity F p₀ H' hR
      rw [inl_eq_s] at hNeInProof hle
      exact hle.trans (h n M ArithmeticActionDenCondition u θ hNeInProof)
  obtain ⟨ψ, hψ, hb⟩ := intermediate_field_eq_algebra_map p₀ hG0Impl hG b
  have val : ∀ (n : ℕ) {M : Type} [Fintype M] {ArithmeticActionDenCondition : B → Finset M}, (∀ b, (ArithmeticActionDenCondition b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (lab node ArithmeticActionDenCondition) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (ArithmeticActionDenCondition b).card := fun n M _ ArithmeticActionDenCondition hM => by
    rw [← pow, ← fam_eq_add ψ (value_ne_zero_node_gt_add h0 n) (lab_ne_zero node hM)]
    exact (value_nonneg_le ψ (lab_node ..)).trans (hb _ ⟨n, M, _, ArithmeticActionDenCondition, hM, rfl⟩ (ne n hM))
  refine ⟨ψ.comapSubmodule Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := val 1 (ArithmeticActionDenCondition := fun _ => (univ : Finset Unit)) fun _ => univ_nonempty
    have h1 := value_nonneg_labelled_tensor ψ (lab node fun _ => (univ : Finset Unit)) (Sum.inl ∘ pos)
    simp only [Nat.cast_one, one_mul, card_univ, Fintype.card_unique, Real.log_one, mul_zero, sum_const_zero,
      add_zero] at this
    exact le_trans (le_add_of_nonneg_right h1) this
  · have := val 0 (ArithmeticActionDenCondition := univNodeMulSingle b) fun b' => ⟨false, by unfold univNodeMulSingle; split_ifs <;> simp⟩
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add,
      sum_eq_single b (fun b' _ hb => by simp [univNodeMulSingle, hb]) (by simp)] at this
    rw [FamNodeData.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (value_nonneg_le ψ (fam_gt_pos node (Sum.inl ∘ pos) b)).trans (this.trans_eq (by simp [univNodeMulSingle]))

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
