-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.Guard

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)


noncomputable section

namespace UnusedVariablesUnusedSectionVarsTheory

def elimEncodeBound : Bool ⊕ Unit → ThreeSymbols := Sum.elim some fun _ => none
def EncodeBoundActCondition (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def encodeBoundMaskedFourVertexModel (act : Prop) (g : ThreeSymbols → SubmoduleAddMonoidAlgebraFrame) (b : Bool ⊕ Unit → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop ((act → EncodeBoundActCondition b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (elimEncodeBound t) else 1

lemma encode_bound_eq_zero (act : Prop) (g : ThreeSymbols → SubmoduleAddMonoidAlgebraFrame) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : encodeBoundMaskedFourVertexModel act g b = 0 := by
  rw [encodeBoundMaskedFourVertexModel, value_eq_zero_convex_hull_perimeters, zero_mul]
  rintro ⟨h, h'⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h ha
    simpa using ((hs _).1 h0).trans ((hs _).1 h1).symm
  · exact h' ha _ h0

lemma inl_eq_encode_bound (act : Prop) (g : ThreeSymbols → SubmoduleAddMonoidAlgebraFrame) (s : ThreeSymbols) : (if act then g s else adjoinEqTop (s = none)) =
    ∑ b : Bool ⊕ Unit → F, adjoinEqTop (∀ c, b (.inl c) = adjoinEqTop (s = some c)) * encodeBoundMaskedFourVertexModel act g b := by
  have two : ∀ Φ : (Unit → F) → SubmoduleAddMonoidAlgebraFrame, ∑ v, Φ v = Φ (fun _ => 0) + Φ fun _ => 1 := fun Φ => by
    rw [← (Equiv.funUnique Unit F).symm.sum_comp]
    exact Fin.sum_univ_two fun a : F => Φ fun _ => a
  rw [inl_eq_sum]
  simp only [Sum.elim_inl, ← funext_iff, ← mul_sum, sum_identity_bool]
  rw [two]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [encodeBoundMaskedFourVertexModel, EncodeBoundActCondition, ha, elimEncodeBound, Fintype.prod_sum_type, indep_in_proof_tactic_sign_type]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : ZeroRelativeInequalityAtSubmodule}

abbrev UniformBoundsImpl (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def cardInl (β ld r : ℕ) (b : UniformBoundsImpl z H → F) (i : UniformBoundsImpl z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then elimCardOrderReductionHypotheses (card H) β ld (elimEncodeBound i.2) else 0
def inlUniformBounds (r : ℕ) (b : UniformBoundsImpl z H → F) : ℕ := subgroupEquivEval fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

lemma card_bound_subgroup_equiv_eval (T : Type) [Fintype T] : subgroupEquivEval (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  have : subgroupEquivEval (fun i : Fin z => i < r) ≤ r := by simp [dep_identity_cond_nonempty_of_card_le, Fin.card_filter_val_lt]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  simp only [sum_identity_cond_nonempty_of_card_le, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma inl_le_card (b : UniformBoundsImpl z H → F) : inlUniformBounds r b ≤ r * card H * 2 :=
  (cand_le fun _ h => h.1).trans ((card_bound_subgroup_equiv_eval Bool).trans_eq (by simp))

lemma card_inl_le_card (b : UniformBoundsImpl z H → F) :
    ∑ i, cardInl β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * inlUniformBounds r b := by
  have e : ∑ i, cardInl β ld r b i = ∑ p : (Fin z × H) × Bool, cardInl β ld r b (p.1, .inl p.2) +
      ∑ p : (Fin z × H) × Unit, cardInl β ld r b (p.1, .inr p.2) := by
    simp only [Fintype.sum_prod_type (α₁ := Fin z × H), Fintype.sum_sum_type, sum_add_distrib]
  rw [e, add_comm]
  refine add_le_add (le_trans ?_ (Nat.mul_le_mul_right _
    ((card_bound_subgroup_equiv_eval (z := z) (H := H) (r := r) Unit).trans_eq (by simp)))) (le_of_eq ?_)
  · rw [sum_identity_cond_nonempty_of_card_le, sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [cardInl]
    split_ifs with h h'
    exacts [(one_mul _).ge, absurd h.1 h', zero_le, zero_le]
  · rw [inlUniformBounds, sum_identity_cond_nonempty_of_card_le, mul_sum]
    exact sum_congr rfl fun p _ => by simp [cardInl, elimEncodeBound, elimCardOrderReductionHypotheses]

lemma card_inl_le_card_uniform_bounds (b : UniformBoundsImpl z H → F) : ∑ i, cardInl β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r :=
  (card_inl_le_card b).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (inl_le_card b)) _).trans_eq (by ring))

def card_gt_cond_nonempty_of_card_le (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma card_gt_eq_v (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, condInProof fl (card_gt_cond_nonempty_of_card_le fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  exacts [⟨false, rfl⟩, ⟨true, by simp [condInProof, card_gt_cond_nonempty_of_card_le]⟩]

def submoduleUniformBounds (fl : G → Equiv.Perm H) (A : LogHeightCondition 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : ThreeSymbols) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ θ : H × G → Fin (elimCardOrderReductionHypotheses (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (card_gt_cond_nonempty_of_card_le fl v q.1) q.2)

def SupportLeLog (r : ℕ) (b : UniformBoundsImpl z H → F) : Option (Fin z × H) → Prop
  | none => #{i : UniformBoundsImpl z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ EncodeBoundActCondition fun t => b (j, t)

lemma card_bound_uniform_bounds (b : UniformBoundsImpl z H → F) : subgroupEquivEval (SupportLeLog r b) ≤ 1 + r * card H := by
  rw [sum_identity_cond_nonempty_of_card_le, Fintype.sum_option]
  refine add_le_add (by split_ifs <;> simp) ?_
  rw [← sum_identity_cond_nonempty_of_card_le fun j => SupportLeLog r b (some j)]
  refine (dep_le_pow (q := fun p : (Fin z × H) × Unit => p.1.1 < r) Prod.fst fun j h => ⟨(j, ()), h.1, rfl⟩).trans ?_
  simpa using card_bound_subgroup_equiv_eval (z := z) (H := H) (r := r) Unit

lemma iff_not_not_card_eq_zero (b : UniformBoundsImpl z H → F) : (∀ i, ¬ SupportLeLog r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → EncodeBoundActCondition fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  simp only [Option.forall, SupportLeLog, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const, not_and,
    forall_and]
  exact ⟨fun h => ⟨h.2, fun j hj t => h.1 (x := (j, t)) hj⟩, fun h => ⟨fun i hi => h.2 i.1 hi i.2, h.1⟩⟩

variable [Fact (2 ≤ z)]
def submoduleIsUnitComap (fl : G → Equiv.Perm H) (A : H → LogHeightCondition 𝓦.W H G β ld) (isUnitComap : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : UniformBoundsImpl z H → F) (v : H) (c : UniformBoundsImpl z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame :=
  c.elim (fun i => submoduleGuard (card_gt_cond_nonempty_of_card_le fl) (fun v w => A i.1.2 (elimEncodeBound i.2) v fun l => w (l.map (isUnitComap v i.1) id))
    (i.1.1 < r ∧ b i = 1) (existsMvPolynomialAeval (cardInl β ld r b) i) v) fun i _ => adjoinEqTop (¬ SupportLeLog r b i)

lemma card_inl_gt [Nonempty H] (fl : G → Equiv.Perm H) (A : H → LogHeightCondition 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.RelativeInequalityAt _ (A q s v))
    (isUnitComap : H → Fin z × H → Bool × Fin β → Λ) (b : UniformBoundsImpl z H → F) (hz : ∑ i, cardInl β ld r b i ≤ z) :
    RelativeInequalityAtElimCondition (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (condInProof fl)
      (fun _ => ∑ i, cardInl β ld r b i)
      (fun x => ∏ j : Fin z × H, encodeBoundMaskedFourVertexModel (j.1 < r) (submoduleUniformBounds fl (A j.2) fun v t => x v (isUnitComap v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, condInProof fl s.1 c = v) ∧ s.2 < ∑ i, cardInl β ld r b i)
      (submoduleIsUnitComap fl A isUnitComap r b) := by
  obtain ⟨h1, h2, h3⟩ := RelativeInequalityAtElimCondition.guard (submodule_gt_guard (Λ := Λ) (card_gt_cond_nonempty_of_card_le fl) (card_gt_eq_v fl) (fun i : UniformBoundsImpl z H => i.1.1 < r ∧ b i = 1)
    (fun i => elimCardOrderReductionHypotheses (card H) β ld (elimEncodeBound i.2)) (fun i v w => A i.1.2 (elimEncodeBound i.2) v fun l => w (l.map (isUnitComap v i.1) id))
    (fun i v => ZeroRelativeInequalityAtSubmodule.comp (hA ..) _) (wd := cardInl β ld r b) (fun i => by rw [cardInl]; congr) rfl hz) (SupportLeLog r b)
  refine ⟨h1, h2.trans ?_, fun x => Eq.trans ?_ (h3 x)⟩
  · have k1Impl : subgroupEquivEval (fun i : UniformBoundsImpl z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 :=
      (cand_le fun _ h => h.1).trans ((card_bound_subgroup_equiv_eval _).trans_eq (by simp))
    have k2Impl := Nat.mul_le_mul_left (card H * card G) (card_inl_le_card_uniform_bounds (β := β) (ld := ld) (r := r) b)
    have k3 := card_bound_uniform_bounds (r := r) b
    rw [← mul_add, mul_assoc, Fintype.card_prod]
    refine Nat.mul_le_mul_left _ ?_
    generalize card H * (ld + 1 + 4 * β * card H) = L at *
    nlinarith [Nat.zero_le (card H * card G * L)]
  · have e : ∀ (j : Fin z × H) (v : H) (m : ℕ) (θ : (Bool × G) × Fin m → 𝓦.W),
        (fun l => Sum.elim (x v) θ (Sum.map (isUnitComap v j) id l)) = Sum.elim (fun t => x v (isUnitComap v j t)) θ :=
      fun j v m θ => by ext (l | l) <;> rfl
    simp only [encodeBoundMaskedFourVertexModel, prod_mul_distrib, prod_identity, iff_not_not_card_eq_zero, e, submoduleUniformBounds, Fintype.prod_prod_type (α₁ := Fin z × H)]
    congr!

end UnusedVariablesUnusedSectionVarsTheory

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
