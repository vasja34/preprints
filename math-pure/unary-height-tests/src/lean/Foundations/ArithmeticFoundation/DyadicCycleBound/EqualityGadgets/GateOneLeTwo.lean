-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def GateCondition (D j s : ℕ) (f : (ι → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  SubmoduleBinaryPolynomial s f ∧ ∀ a, CoeffSupportCondition j (j + 1) (f a) ∧ idealEqLog D (f a) ≤ 2 ^ (2 * s)

def ElimConditionGateOneLeTwo (g : (ι → SubmoduleIdealMvPowerSeries l) → SubmoduleIdealMvPowerSeries l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma ElimConditionGateOneLeTwo.exists_arithmetic_abelian_heights (i : ι) : ElimConditionGateOneLeTwo fun x : ι → SubmoduleIdealMvPowerSeries l => x i := ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma ElimConditionGateOneLeTwo.opt (o : Option κ) (r : κ → ι) : ElimConditionGateOneLeTwo fun x : ι → SubmoduleIdealMvPowerSeries l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

lemma submodule_gt_sum_gate_one_le_two {J : Type} [Fintype J] {Φ : J → (ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ c, HasSubmoduleBound s (Φ c)) :
    HasSubmoduleBound (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have hSubmoduleGtSubmoduleCard := submodule_gt_ring (submodule_card_arg_tag J fun b => adjoinEqTop (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  have gate := submodule_gt_prod fun c => act_out_matrix _ _ _ _ (CompCondition.exists_arithmetic_abelian_heights (Sum.inr c : ι ⊕ J)) (submodule_gt_ring (h c) Sum.inl)
  refine submodule_in_proof_const (submodule_card (hSubmoduleGtSubmoduleCard.mul gate)) fun x => ?_
  refine Fintype.sum_of_injective (fun c => Pi.single c (1 : F)) (fun c c' e => ?_) _ _ (fun b hb => ?_) fun c => ?_
  · by_contra hNeInProof
    simpa [hNeInProof] using congrFun e c
  · exact mul_eq_zero_of_left (value_eq_zero_convex_hull_perimeters fun ⟨c, e⟩ => hb ⟨c, e.symm⟩) _
  · rw [one_identity_equivalence_loc ⟨c, rfl⟩, one_mul, Fintype.prod_eq_single c fun c' hc => by simp [hc]]
    simp

namespace GateCondition
variable {f g : (ι → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame}

lemma mono (h : GateCondition D j s f) (hs : s ≤ s') : GateCondition D j s' f :=
  ⟨submodule_in_proof_arg_comp h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : GateCondition D j s f) (e : ∀ a, g a = f a) : GateCondition D j s g := by rwa [funext e]

lemma comp [Nonempty κ] (h : GateCondition D j s f) {t : (κ → SubmoduleIdealMvPowerSeries l) → ι → SubmoduleIdealMvPowerSeries l} (ht : ∀ i, ElimConditionGateOneLeTwo (t · i)) :
    GateCondition D j s fun x => f (t x) := by
  refine ⟨HasSubmoduleBound.comp h.1 (g := fun x q => t (fun k p => x (k, p)) q.1 q.2) fun q => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht q.1
  simp only [hr]
  cases r with
  | none => exact CompCondition.const 0
  | some k => exact CompCondition.exists_arithmetic_abelian_heights (k, q.2)

lemma inl_mem_inr {J : Type} [Fintype J] {f : J → (ι → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ c, GateCondition D j s (f c)) :
    GateCondition D j (card J * s) fun x => ∏ c, f c x := by
  refine ⟨submodule_gt_prod fun c => (h c).1, fun a => ⟨CoeffSupportCondition.inl_mem_inr fun c _ => ((h c).2 a).1, (prod_bound ..).trans ?_⟩⟩
  refine (prod_le_prod₀ (fun c _ => value_nonneg ..) fun c _ => ((h c).2 a).2).trans_eq ?_
  rw [prod_const, ← pow_mul, card_univ]
  congr 1; ring

private lemma sum_le_pow_val_left_ne_zero_of_mul {J : Type} [Fintype J] {w : J → SubmoduleAddMonoidAlgebraFrame} {n : ℕ} (hJImpl : card J ≤ 2 ^ n)
    (h : ∀ c, idealEqLog D (w c) ≤ 2 ^ (2 * s)) (hs : n + 2 * s ≤ 2 * s') : idealEqLog D (∑ c, w c) ≤ 2 ^ (2 * s') := by
  refine (sum_bound_sum_product_formulas ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans ?_)
  have hJ' : (card J : ℝ) ≤ 2 ^ n := by exact_mod_cast hJImpl
  rw [card_univ, nsmul_eq_mul]
  calc _ ≤ (2 : ℝ) ^ n * 2 ^ (2 * s) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hs

lemma mpr_in_proof {B : Type} [Fintype B] {f : (ι ⊕ B → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (h : GateCondition D j s f) :
    GateCondition D j (card B * 2 ^ l + s) fun x => ∑ b : B → SubmoduleIdealMvPowerSeries l, f (Sum.elim x b) := by
  refine ⟨?_, fun a => ⟨CoeffSupportCondition.mpr_in_proof fun b _ => (h.2 _).1,
    sum_le_pow_val_left_ne_zero_of_mul (n := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) (fun b => (h.2 _).2) (by omega)⟩⟩
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card (B := B × BinaryVector l) (submodule_gt_ring h.1
    fun y => y.1.elim (fun i => .inl (i, y.2)) fun b => .inr (b, y.2))) (by simp)) fun x => ?_
  refine ((Equiv.curry B (BinaryVector l) F).sum_comp _).symm.trans (sum_congr rfl fun u _ => congrArg _ ?_)
  ext (i | i) <;> rfl

lemma add {J : Type} [Fintype J] {f : J → (ι → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ c, GateCondition D j s (f c)) :
    GateCondition D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨submodule_gt_sum_gate_one_le_two fun c => (h c).1, fun a => ⟨CoeffSupportCondition.mpr_in_proof fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have := Nat.mul_le_mul_right (10 * s) (Fintype.card_pos (α := J))
  exact sum_le_pow_val_left_ne_zero_of_mul Nat.lt_two_pow_self.le (fun c => ((h c).2 a).2) (by omega)

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    GateCondition D j (card J * 2 ^ l) fun x : ι → SubmoduleIdealMvPowerSeries l => adjoinEqTop (∀ c, x (a c) = x (b c)) := by
  refine ⟨?_, fun x => ⟨(SignTypeExactsCondition.adjoin_eq_top _).ep_impl, (one_bound_add_monoid_algebra_sign_type _).trans (one_le_pow₀ one_le_two)⟩⟩
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_gt fun c => submodule_gt fun p : BinaryVector l => submodule_gt_arg_comp (CompCondition.exists_arithmetic_abelian_heights (a c, p)) (CompCondition.exists_arithmetic_abelian_heights (b c, p))
    (CompCondition.exists_arithmetic_abelian_heights (a c, p)) fun u v _ => u = v) (by simp)) fun x => propext_exacts_eq ?_
  simp only [funext_iff]

end GateCondition

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
