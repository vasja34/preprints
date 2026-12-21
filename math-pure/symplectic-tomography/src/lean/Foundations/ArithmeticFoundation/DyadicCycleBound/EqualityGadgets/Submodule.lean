-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.Valid

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid
variable {𝓦 : ZeroRelativeInequalityAtSubmodule} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma elim_row_bound (row s) : elimRow row s ≤ 8 := by rcases s with (_ | _) | _ <;> cases row <;> simp [elimRow]

def RowSubmoduleCondition (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < elimRow row (st t.1)
def submoduleRow {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W := x v (cl v (r + 4 * j))
def mulIdentityEqualityGadgets (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop ok * ∏ j : Fin z, if j < c then ψ (st j) (submoduleRow cl j x) else 1
def submoduleBool (A : IsCompactIsOpenCondition 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z) (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : SubmoduleAddMonoidAlgebraFrame :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (elim_row_bound ..)))))
  else 1
def CondLenCondition (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop := (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def CondSideRowCondition {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ) (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (condSide row s true) (.inr (false, p)) = w (condSide row s false) (.inl (cl (condSide row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma row_eq_elim_row : subgroupEquivEval (RowSubmoduleCondition row c st) = ∑ j : Fin z, if j < c then elimRow row (st j) else 0 := by
  rw [sum_identity_relative_inequality_at]
  refine sum_congr rfl fun j _ => ?_
  have := elim_row_bound row (st j)
  split_ifs with h
  · simp [RowSubmoduleCondition, h, dep_identity_cond_nonempty_of_card_le, Fin.card_filter_val_lt, this]
  · simp [RowSubmoduleCondition, h]
lemma sum_eq_mul_submodule (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, smul_eq_mul, min_eq_right hc, mul_comm]
lemma row_le_mul (hc : c ≤ z) : subgroupEquivEval (RowSubmoduleCondition row c st) ≤ 8 * c := by
  rw [row_eq_elim_row, ← sum_eq_mul_submodule hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [elim_row_bound .., le_rfl]
lemma add_eq_is_right (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) : ∃ J : ℕ, J ≤ c ∧ subgroupEquivEval (RowSubmoduleCondition true c st) + J = 8 * c ∧
    subgroupEquivEval (RowSubmoduleCondition false c st) = 3 * c + 5 * J + 5 * subgroupEquivEval fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨subgroupEquivEval fun j : Fin z => j < c ∧ st j = .inl true,
    (cand_le fun _ h => h.1).trans (by simp [dep_identity_cond_nonempty_of_card_le, Fin.card_filter_val_lt]), ?_, ?_⟩ <;>
  · rw [row_eq_elim_row]
    simp only [sum_identity_cond_nonempty_of_card_le, ← sum_eq_mul_submodule hc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j < c <;> rcases st j with (_ | _) | _ <;> simp [elimRow, h]

variable (row c st) in
abbrev ValuationSubringEquivPermToLexData := Σ j : {j : Fin z // j < c}, Fin (elimRow row (st j))
def evalEqUniv (t : ValuationSubringEquivPermToLexData row c st) : Fin z := .ofNat z (finrankLeMinpoly (RowSubmoduleCondition row c st) (t.1, t.2.castLE (elim_row_bound ..)))
lemma row_identity_guard (hc : 8 * c ≤ z) (t : ValuationSubringEquivPermToLexData row c st) :
    evalEqUniv t = finrankLeMinpoly (RowSubmoduleCondition row c st) (t.1, t.2.castLE (elim_row_bound ..)) ∧ evalEqUniv t < subgroupEquivEval (RowSubmoduleCondition row c st) := by
  have h1 : _ < subgroupEquivEval _ := card_lt_card_equiv_fin_lt (S := RowSubmoduleCondition row c st) (j := (t.1, t.2.castLE (elim_row_bound ..))) ⟨t.1.2, t.2.2⟩
  have h2 := row_le_mul (row := row) (c := c) (st := st) (by omega)
  simp only [evalEqUniv, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
lemma row_injective (hc : 8 * c ≤ z) : (evalEqUniv : ValuationSubringEquivPermToLexData row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ H
  have := i_eq_j (S := RowSubmoduleCondition row c st) ⟨hj, i.2⟩ ⟨hj', i'.2⟩
    ((row_identity_guard hc _).1.symm.trans ((congrArg _ H).trans (row_identity_guard hc _).1))
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 this
  congr 1; exact Fin.ext (congrArg Fin.val h :)
lemma row_iff (hc : 8 * c ≤ z) (p : Fin z) : (∃ t : ValuationSubringEquivPermToLexData row c st, evalEqUniv t = p) ↔ p < subgroupEquivEval (RowSubmoduleCondition row c st) :=
  ⟨fun ⟨t, h⟩ => h ▸ (row_identity_guard hc t).2, fun h => by
    obtain ⟨⟨j, i⟩, a, b⟩ := n_identity_arg_comp h
    exact ⟨⟨⟨j, a.1⟩, ⟨i, a.2⟩⟩, Fin.ext ((row_identity_guard hc _).1.trans b)⟩⟩

def inlMemCone (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : ValuationSubringEquivPermToLexData row c st → 𝓦.W) (v : Fin 4) (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend evalEqUniv θ 0 u.2)
      (if u.2 < c * 4 then x (condSide row (v = 2) false) (cl (condSide row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma row_injective_submodule (hc : 8 * c ≤ z) : (inlMemCone cl x : (ValuationSubringEquivPermToLexData row c st → 𝓦.W) → _).Injective := fun θ θ' H =>
  funext fun t => by simpa [inlMemCone, (row_injective hc).extend_apply] using congrFun₂ H 0 (true, evalEqUniv t)
lemma value_eq_zero_submodule (hc : 8 * c ≤ z) (θ : ValuationSubringEquivPermToLexData row c st → 𝓦.W) (v u) (h : ¬ CondLenCondition c (subgroupEquivEval (RowSubmoduleCondition row c st)) v u) :
    inlMemCone cl x θ v u = 0 := by
  obtain ⟨b, p⟩ := u
  by_cases a : v = 0 ∨ v = 2
  swap; · exact ite_eq_right a
  refine (ite_eq_left a).trans ?_
  cases b
  exacts [ite_eq_right fun h' => h ⟨a, h'⟩,
    Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ fun h' => h ⟨a, (row_iff hc p).1 h'⟩]
lemma row_gt_elim (θ : ValuationSubringEquivPermToLexData row c st → 𝓦.W) :
    CondSideRowCondition row c (subgroupEquivEval (RowSubmoduleCondition row c st)) cl fun v => Sum.elim (x v) (inlMemCone cl x θ v) :=
  ⟨by rintro (_ | _) p hp <;> exact ite_eq_left hp, fun _ _ => rfl⟩
lemma exp_identity_gt_matrix (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (matrix_le_pow_norm_flags : ∀ v u, ¬ CondLenCondition c (subgroupEquivEval (RowSubmoduleCondition row c st)) v u → y v u = 0)
    (mulGeSt : CondSideRowCondition row c (subgroupEquivEval (RowSubmoduleCondition row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : ValuationSubringEquivPermToLexData row c st → 𝓦.W, inlMemCone cl x θ = y := by
  refine ⟨fun t => y 0 (true, evalEqUniv t), funext₂ fun v ⟨b, p⟩ => ?_⟩
  simp only [inlMemCone]
  by_cases hvImpl : v = 0 ∨ v = 2
  swap; · rw [ite_eq_right hvImpl, matrix_le_pow_norm_flags _ _ fun h => hvImpl h.1]
  rw [ite_eq_left hvImpl]
  cases b
  · simp only [cond]; split_ifs with hp
    · rcases hvImpl with rfl | rfl
      exacts [(mulGeSt.1 false p hp).symm, (mulGeSt.1 true p hp).symm]
    · exact (matrix_le_pow_norm_flags _ _ fun h => hp h.2).symm
  · by_cases hp : ∃ t : ValuationSubringEquivPermToLexData row c st, evalEqUniv t = p
    · obtain ⟨t, rfl⟩ := hp
      simp only [cond, (row_injective hc).extend_apply]
      rcases hvImpl with rfl | rfl
      exacts [rfl, mulGeSt.2 _ (row_identity_guard hc t).2]
    · rw [matrix_le_pow_norm_flags v (true, p) fun h => hp ((row_iff hc p).2 h.2), Bool.cond_true]
      exact Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ hp

variable {A : IsCompactIsOpenCondition 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame}
lemma submodule_eq_side (hc : 8 * c ≤ z) (θ : ValuationSubringEquivPermToLexData row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, submoduleBool A row c cl v j (st j) (fun i => finrankLeMinpoly (RowSubmoduleCondition row c st) (j, i)) (Sum.elim (x v) (inlMemCone cl x θ v)) =
      ∏ side, A row (st j) side (Sum.elim (fun p => submoduleRow cl j x (condSide row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have lt : ∀ r : Fin 4, (r : ℕ) + 4 * j.1 < c * 4 := fun r => by have := r.2; have := j.2; omega
  have copy : ∀ r v : Fin 4, (if (Fin.ofNat z (r + 4 * j.1) : ℕ) < c * 4 then
      x v (cl v (Fin.ofNat z (r + 4 * j.1))) else 0) = x v (cl v (r + 4 * j.1)) := fun r v => by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((lt r).trans_le (by omega : c * 4 ≤ z)), lt, ite_true]
  have pass := fun i => (row_injective hc).extend_apply θ 0 ⟨j, i⟩
  simp only [submoduleBool, Fin.prod_univ_four, Fin.reduceEq, or_false, false_or, or_self, false_and, true_and, ite_false,
    j.2, ite_true, mul_one, Fintype.prod_bool]
  rw [mul_comm]
  refine congrArg₂ _ (congrArg (A row _ true) ?_) (congrArg (A row _ false) ?_) <;> ext (⟨_ | _, r⟩ | i)
  exacts [copy .., rfl, pass i, copy .., rfl, pass i]

def submoduleIsCompactIsOpenCondition (A : IsCompactIsOpenCondition 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame :=
  j.elim (fun _ => adjoinEqTop ok) fun j => submoduleBool A row c cl v j (st j) fun i => finrankLeMinpoly (RowSubmoduleCondition row c st) (j, i)

lemma submodule_identity_submodule (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : mulIdentityEqualityGadgets ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, adjoinEqTop (∀ u, ¬ CondLenCondition c (subgroupEquivEval (RowSubmoduleCondition row c st)) v u → y v u = 0) *
        ∏ j, submoduleIsCompactIsOpenCondition A row c cl st ok v j (Sum.elim (x v) (y v))) *
      adjoinEqTop (CondSideRowCondition row c (subgroupEquivEval (RowSubmoduleCondition row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases hok : ok
  swap; · simp [mulIdentityEqualityGadgets, submoduleIsCompactIsOpenCondition, hok, Fintype.prod_option]
  have recInProof : ∀ f : Fin z → SubmoduleAddMonoidAlgebraFrame, (∏ j, if j.1 < c then f j else 1) = ∏ j : {j : Fin z // j < c}, f j := fun f => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) _
  simp only [mulIdentityEqualityGadgets, one_identity_equivalence_loc hok, one_mul, recInProof, h, ← prod_eq_sum_tactic_sign_type]
  refine Fintype.sum_of_injective (inlMemCone cl x) (row_injective_submodule hc) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra hNeInProof
    exact hy (exp_identity_gt_matrix hc (fun v => prod_identity_indep (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul hNeInProof) v (mem_univ v)))) (prod_identity_indep (right_ne_zero_of_mul hNeInProof)))
  · simp only [one_identity_equivalence_loc (row_gt_elim θ), one_identity_equivalence_loc (value_eq_zero_submodule hc θ _), one_mul, mul_one, Fintype.prod_option, submoduleIsCompactIsOpenCondition,
      Option.elim, one_identity_equivalence_loc hok, ← submodule_eq_side hc θ]
    rw [prod_comm (s := (univ : Finset (Fin 4))), ← recInProof fun j => ∏ v, submoduleBool A row c cl v j (st j)
      (fun i => finrankLeMinpoly (RowSubmoduleCondition row c st) (j, i)) (Sum.elim (x v) (inlMemCone cl x θ v))]
    exact prod_congr rfl fun j _ => by split_ifs with hj <;> simp [submoduleBool, hj]

lemma mul_identity_row (hA : ∀ s side, 𝓦.RelativeInequalityAt _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    RelativeInequalityAtFinrankCondition (U := Bool × Fin z) (52 * c + 4) (mulIdentityEqualityGadgets ψ c cl st ok) (CondSideRowCondition row c (subgroupEquivEval (RowSubmoduleCondition row c st)) cl)
      (CondLenCondition c (subgroupEquivEval (RowSubmoduleCondition row c st))) (submoduleIsCompactIsOpenCondition A row c cl st ok) := by
  have hS := row_le_mul (row := row) (c := c) (st := st) (by omega)
  refine ⟨?_, (sum_le_card_nsmul _ _ (12 * c + (1 + c)) fun v _ => add_le_add ?_ ?_).trans (by simp; omega),
    fun x => submodule_identity_submodule h hc ok⟩
  · rintro v (_ | j)
    · exact 𝓦.coeff_eq_support (adjoinEqTop _) (by rw [indep_in_proof_tactic_sign_type]; split_ifs <;> simp)
    · unfold submoduleIsCompactIsOpenCondition submoduleBool; dsimp only [Option.elim]; split_ifs; exacts [ZeroRelativeInequalityAtSubmodule.comp (hA ..) _, 𝓦.coeff_eq_support _ (.inr rfl)]
  · refine (cand_le fun _ h => h.2).trans ?_
    generalize subgroupEquivEval (RowSubmoduleCondition row c st) = r at *
    rw [sum_identity_relative_inequality_at]; simp [dep_identity_cond_nonempty_of_card_le, Fin.card_filter_val_lt]; omega
  · rw [sum_identity_cond_nonempty_of_card_le, Fintype.sum_option, ← sum_identity_cond_nonempty_of_card_le]
    refine add_le_add (by split_ifs <;> simp) ((cand_le (q := fun j : Fin z => j < c) fun j h => by_contra
      fun hj => h (funext fun w => ite_eq_right fun e => hj e.2)).trans (by simp [dep_identity_cond_nonempty_of_card_le, Fin.card_filter_val_lt]))

lemma submodule_eq_mul_identity (κ : Fin z → DualNumber) : ∏ j : Fin z, submoduleValid (fun s => ψ s (submoduleRow cl j x)) (j < c) (κ j) =
    mulIdentityEqualityGadgets ψ c cl (fun j => encodeBoundMaskedFourVertexModel (κ j)) (∀ j : Fin z, ActValidCondition (j < c) (κ j)) x := by
  simp only [submoduleValid, mulIdentityEqualityGadgets, prod_mul_distrib, prod_identity]

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
