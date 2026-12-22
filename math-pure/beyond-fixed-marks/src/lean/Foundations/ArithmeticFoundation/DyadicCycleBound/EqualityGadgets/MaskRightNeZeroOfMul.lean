-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.MaskedFourVertexModel

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

namespace mvPowerSeriesImpIntermediateField

def zModMaskRightNeZeroOfMul : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def normLeC : Fin 4 → Bool := ![false, false, true, true]
lemma cond_eq_s : ∀ s, condValCondition (zModMaskRightNeZeroOfMul s) (normLeC s) = s := by decide
lemma cond_eq_b : ∀ v b, normLeC (condValCondition v b) = b := by decide

section maskMaskRightNeZeroOfMul
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def ArithmeticAbelianHeightsConditionMaskRightNeZeroOfMul (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = submoduleGtAct (m none · = 1) d k) ∧ ∀ b j, u b j = submoduleGtAct (m (some b) · = 1) d (ε b j)

lemma cond_identity_mask_right_ne_zero_of_mul (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (adjoinEqTop (∀ v, ArithmeticAbelianHeightsConditionMaskRightNeZeroOfMul ε m (d v) L fun b => u (condValCondition v b)) : SubmoduleAddMonoidAlgebraFrame) =
      adjoinEqTop (MaskCondition m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_identity_unit (fun a h ch e hm v v' hl => ?_) fun h => ⟨(fun k => submoduleGtAct (m none · = 1) (d 0) k,
    fun s j => submoduleGtAct (m (some (normLeC s)) · = 1) (d (zModMaskRightNeZeroOfMul s)) (ε (normLeC s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩,
    fun a ha => Prod.ext (funext (ha 0).1) (funext₂ fun s j => ?_)⟩
  · rcases ch with _ | b
    · exact (iff_val_trans_le (Equiv.refl (Fin N')) h0 _ _).1 (fun k => ((h v).1 k).symm.trans ((h v').1 k)) e hm
    · refine (iff_val_trans_le (ε b) (h1 b) _ _).1 (fun k => ((h v).2 b k).symm.trans ?_) e hm
      exact (congrArg (a.2 · k) (hl : condValCondition v b = condValCondition v' b)).trans ((h v').2 b k)
  · exact (iff_val_trans_le (Equiv.refl (Fin N')) h0 _ _).2 (fun e he => h none e he 0 v trivial) k
  · simp only [cond_eq_b]
    refine (iff_val_trans_le (ε b) (h1 b) _ _).2 (fun e he => h (some b) e he _ v ?_) j
    have := cond_eq_s (condValCondition v b)
    rwa [cond_eq_b] at this
  · have := (ha (zModMaskRightNeZeroOfMul s)).2 (normLeC s) j
    simpa only [cond_eq_s] using this

lemma cond_in_proof_mask_right_ne_zero_of_mul (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, adjoinEqTop (ArithmeticAbelianHeightsConditionMaskRightNeZeroOfMul ε m d L fun b => u (condValCondition v b)) * T v d =
      ∑ d : Fin 4 → J → F, adjoinEqTop (MaskCondition m d) * ∏ v, T v (d v) := by
  simp only [← sum_identity_cond_false, prod_mul_distrib, prod_identity, ← cond_identity_mask_right_ne_zero_of_mul ε h0 h1, sum_mul]
  rw [sum_comm (γ := Fin 4 → J → F)]
  exact sum_congr rfl fun L _ => sum_comm
end maskMaskRightNeZeroOfMul

def surjectiveIffValuation (x w : ℕ) (b : Bool) : AddSubgroupInProof x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma add_identity_mask_right_ne_zero_of_mul {x w : ℕ} (j : AddSubgroupInProof x w) : (surjectiveIffValuation x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma add_identity_equality_gadgets {x w : ℕ} (j : AddSubgroupInProof x w) : (surjectiveIffValuation x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def MvPolynomialSubringCondition (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma MvPolynomialSubringCondition.to_p_identity {w c c' P : ℕ} (h : MvPolynomialSubringCondition w c P) (h' : MvPolynomialSubringCondition w c' P) : c = c' := by
  have k : ∀ {a b}, MvPolynomialSubringCondition w a P → MvPolynomialSubringCondition w b P → a ≤ b := fun {a b} h h' =>
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by have := h.2; have := h'.1; rw [Nat.succ_mul]; omega))
  exact (k h h').antisymm (k h' h)
lemma submodule_eq_one_mask_right_ne_zero_of_mul {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (adjoinEqTop (MvPolynomialSubringCondition w c P) : SubmoduleAddMonoidAlgebraFrame) = 1 := by
  have h1 := Nat.div_mul_le_self (P + w - 1) w
  have h2 := Nat.lt_div_mul_add (a := P + w - 1) hw
  refine (sum_identity_unit (p := True) (fun _ _ => trivial) fun _ => ?_).trans one_identity_convex_hull_perimeters
  have hc : MvPolynomialSubringCondition w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [mul_add, mul_comm]; omega)⟩, hc, fun c h => Fin.ext (h.to_p_identity hc)⟩

namespace MaskedFourVertexModel
variable {E intermediateFieldFinInf Y Bl subalgebraEvalDistinctEqComapSubmodule : Type} [Fintype E] [Fintype Bl] [Fintype intermediateFieldFinInf] [Fintype subalgebraEvalDistinctEqComapSubmodule] (S : MaskedFourVertexModel (subalgebraEvalDistinctEqComapSubmodule → F) E intermediateFieldFinInf Y)
  {x w N : ℕ} (i : ℕ) (Q : intermediateFieldFinInf → ℕ → Prop) (q : Bl × subalgebraEvalDistinctEqComapSubmodule ⊕ Fin N ↪ Fin w)

def filterLocal (c : ℕ) (v : Fin 4) (cd : Bl → subalgebraEvalDistinctEqComapSubmodule → F) (L : Fin N → F) (y : Bl → Y → F) (u : Bool → AddSubgroupInProof (x + 1) w → F) :
    SubmoduleAddMonoidAlgebraFrame := adjoinEqTop (S.IsAlgebraicSubringCondition Q cd ∧ MvPolynomialSubringCondition w c (wt (S.maskSubmodule cd (some false)))) *
  ∑ d : Bl × E → F, adjoinEqTop (ArithmeticAbelianHeightsConditionMaskRightNeZeroOfMul (surjectiveIffValuation (x + 1) w) (S.maskSubmodule cd) d L u) * S.trdegEqCardinal i v cd y d

def ring (e : Bl × Y → AddSubgroupInProof x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ AddSubgroupInProof x w ⊕ Bool × AddSubgroupInProof (x + 1) w → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.filterLocal i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : Bl × Y → AddSubgroupInProof x w}
lemma c_identity_mask_right_ne_zero_of_mul {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have k := (prod_identity_indep (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have k' := (prod_identity_indep (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp only [hy] at k
  exact Fin.ext (k.to_p_identity k')

lemma inr_eq_zero_mask_right_ne_zero_of_mul (hm : ∀ cd : Bl → subalgebraEvalDistinctEqComapSubmodule → F, wt (S.maskSubmodule cd (some false)) + wt (S.maskSubmodule cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  have k := (prod_identity_indep (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((prod_identity_indep (left_ne_zero_of_mul hd)).2 b j).trans (value_eq_zero_equality_gadgets ?_ _)
  have := hm fun b k => y (.inl (q (.inl (b, k))))
  cases b
  · have := Nat.mul_le_mul_left w (not_lt.1 (by simpa using hj) : c.1 ≤ j.1.1)
    refine k.1.trans ?_
    rw [add_identity_mask_right_ne_zero_of_mul, mul_comm]; omega
  · have h1 : j.1.1 + 1 ≤ c := hj.2 rfl
    have h2 := c.2
    have h3 := Nat.mul_le_mul_left w (show x + 1 ≤ (x + 1 - (j.1.1 + 1)) + c by omega)
    have h4 := k.2
    rw [add_identity_equality_gadgets]
    rw [mul_add, mul_add, mul_comm w x, mul_comm w c] at h3
    omega

lemma elim_identity_mask_right_ne_zero_of_mul (hw : 0 < w)
    (hm : ∀ cd : Bl → subalgebraEvalDistinctEqComapSubmodule → F, wt (S.maskSubmodule cd (some false)) + wt (S.maskSubmodule cd (some true)) ≤ x * w)
    (hN : ∀ cd : Bl → subalgebraEvalDistinctEqComapSubmodule → F, S.IsAlgebraicSubringCondition Q cd → wt (S.maskSubmodule cd none) ≤ N) (X : Fin 4 × AddSubgroupInProof x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → AddSubgroupInProof (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (condValCondition v p.1) p.2)) =
    S.matrixNeNatAbs i Q fun b v r => X (v, e (b, r)) := by
  have h4 : ∀ p : Prop, ∏ _v : Fin 4, (adjoinEqTop p : SubmoduleAddMonoidAlgebraFrame) = adjoinEqTop p := fun p => by rw [prod_identity]; simp
  simp only [ring, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum]
  rw [sum_congr rfl fun (c : Fin (x + 1)) _ => range_identity_tactic_sign_type 0 q q.injective fun a => ∑ u : Fin 4 → AddSubgroupInProof (x + 1) w → F, ∏ v,
    S.filterLocal i Q c v (fun b k => a (.inl (b, k))) (fun k => a (.inr k)) (fun b r => X (v, e (b, r)))
      fun b j => u (condValCondition v b) j, sum_comm, inl_eq_sum, matrixNeNatAbs, ← sum_identity_tactic_sign_type]
  refine sum_congr rfl fun cd _ => ?_
  simp only [filterLocal, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum, ← sum_mul, ← mul_identity_tactic_sign_type]
  by_cases hA : S.IsAlgebraicSubringCondition Q fun b k => cd (b, k)
  swap
  · simp only [value_eq_zero_convex_hull_perimeters hA, zero_mul]
  have := hm fun b k => cd (b, k)
  rw [submodule_eq_one_mask_right_ne_zero_of_mul hw (by omega), mul_one, term_mask_submodule, cond_in_proof_mask_right_ne_zero_of_mul _ (hN _ hA)]
  rintro (_ | _) <;> rw [add_mul] <;> omega

lemma submodule_card_mask_right_ne_zero_of_mul [V : Val] (hS : S.IntermediateFieldValMaskMaskData V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card Bl + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (Bl × E) + (x + 1) * w ≤ Z) (h4 : card (Bl × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    HasSubmoduleBound (10 ^ 6 * (card intermediateFieldFinInf + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let ι := Fin w ⊕ AddSubgroupInProof x w ⊕ Bool × AddSubgroupInProof (x + 1) w
  let cd : (ι → F) → Bl → subalgebraEvalDistinctEqComapSubmodule → F := fun y b k => y (.inl (q (.inl (b, k))))
  have lc : ∀ b k, CompCondition (cd · b k) := fun _ _ => CompCondition.exists_arithmetic_abelian_heights _
  have hInlIdentityIsAlgebraicIntermediateField : ∀ b k, CompCondition fun y : ι ⊕ Bl × E → F => cd (fun j => y (.inl j)) b k := fun b k => (lc b k).support_eq_algebra_map Sum.inl
  have p1 := submodule_gt fun k : Fin w => submodule_gt_arg_comp (ι := ι) (CompCondition.exists_arithmetic_abelian_heights (.inl k)) (CompCondition.exists_arithmetic_abelian_heights (.inl k)) (CompCondition.exists_arithmetic_abelian_heights (.inl k))
    fun z _ _ => (¬ ∃ a, q a = k) → z = 0
  have p2 := submodule_gt_host (submodule_gt_masked_four_vertex_model hS lc Q) (submodule_gt_elim (hS.mask (some false)) lc
    (submodule_gt_eval_distinct_eq_comap_submodule (a := fun y p => y (.inr p)) (fun _ => CompCondition.exists_arithmetic_abelian_heights _) (MvPolynomialSubringCondition w c)))
  have p3Impl := submodule_gt_elim (hS.mask none) hInlIdentityIsAlgebraicIntermediateField (submodule_gt_out (Equiv.refl (Fin N)) (act := fun y p => y (.inr p))
    (val := fun y p => y (.inl (.inr p))) (out := fun y k => y (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ)
    (fun _ => CompCondition.exists_arithmetic_abelian_heights _) (fun _ => CompCondition.exists_arithmetic_abelian_heights _) fun _ => CompCondition.exists_arithmetic_abelian_heights _)
  have primrecGtPair := submodule_gt fun b : Bool => submodule_gt_elim (hS.mask (some b)) hInlIdentityIsAlgebraicIntermediateField (submodule_gt_out (surjectiveIffValuation (x + 1) w b)
    (act := fun y p => y (.inr p)) (val := fun y p => y (.inl (.inr p)))
    (out := fun y j => y (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ)
    (fun _ => CompCondition.exists_arithmetic_abelian_heights _) (fun _ => CompCondition.exists_arithmetic_abelian_heights _) fun _ => CompCondition.exists_arithmetic_abelian_heights _)
  have primrecGt := submodule_gt_intermediate_field_val_mask_mask_data hS hInlIdentityIsAlgebraicIntermediateField v (y := fun y b r => y (.inl (.inr (.inl (e (b, r)))))) (d := fun y p => y (.inr p))
    (fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) fun _ => CompCondition.exists_arithmetic_abelian_heights _
  refine submodule_in_proof_arg_comp (p1.mul (p2.mul (submodule_card ((submodule_gt_host p3Impl primrecGtPair).mul primrecGt)))) ?_
  simp only [Fintype.card_fin, Fintype.card_bool]
  have a1 : Z * 1 ≤ Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have a2 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h3
  have a3 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h4
  have a4Impl : (card intermediateFieldFinInf + 1) * (card Bl + 1) ≤ (card intermediateFieldFinInf + 1) * (Z * (σ + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
  simp only [mul_assoc] at a2 a3 a4Impl ⊢
  generalize Z * (σ + 2) ^ 3 = U at *
  rw [add_mul (card intermediateFieldFinInf) 1 U] at *
  omega
end MaskedFourVertexModel
end mvPowerSeriesImpIntermediateField
end
end ArithmeticProofFramework.DyadicCycleBound
