-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CastSuccVal

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

namespace AtTopCondition
variable {𝓛 : MatrixSubmoduleSrcData} {x c s α sc termTermLift : ℕ}

def comapDistinct (γ : 𝓛.SubalgebraCenterInvariant) (g : BinaryVector 𝓛.T) (k : Fin 𝓛.k₀) : F := γ g (.inl k)

def term (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (submoduleValFrameCellsData : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant ⊕ Bool × 𝓛.SubalgebraValuationSubring → F) → SubmoduleAddMonoidAlgebraFrame)
    (w : BinaryVector 𝓛.T → EvalBallCondition 𝓛 → F) (γ : 𝓛.SubalgebraCenterInvariant) (u : BinaryVector 𝓛.T → MatrixSubmoduleZModCastSuccVal 𝓛 → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (P.good (comapDistinct γ)) * ((P.card_bound_card_condition (comapDistinct γ)).submoduleZMod γ (submoduleCastSuccVal w) * (P.card_bound_card_condition (comapDistinct γ)).submoduleSumProductFormulas 0 γ (inlCons 0 w) (intermediateFieldIdentity u 0)) *
    (P.card_bound_card_condition (comapDistinct γ)).submoduleSumProductFormulas 1 γ (inlCons 1 w) (intermediateFieldIdentity u (.last _)) *
    ∏ c, submoduleValFrameCellsData c fun g i => argInl (P.card_bound_card_condition (comapDistinct γ)) w γ u g (submonoidEndSubring c i)

def toFunInvFunTermLift (𝓛 : MatrixSubmoduleSrcData) : (BinaryVector 𝓛.T → MatrixSubmoduleZModCastSuccVal 𝓛 → F) ≃ (Fin (𝓛.H + 1 + 1) → 𝓛.SubringMvPolynomial) where
  toFun := intermediateFieldIdentity
  invFun sg g k := sg k.1 g k.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma eval_identity_term_lift (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (submoduleValFrameCellsData : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant ⊕ Bool × 𝓛.SubalgebraValuationSubring → F) → SubmoduleAddMonoidAlgebraFrame)
    (w : BinaryVector 𝓛.T → EvalBallCondition 𝓛 → F) :
    ∑ b : BinaryVector 𝓛.T → MatrixSubmoduleZMod 𝓛 ⊕ MatrixSubmoduleZModCastSuccVal 𝓛 → F, term P submoduleValFrameCellsData w (fun g k => b g (.inl k)) (fun g k => b g (.inr k)) =
      P.natDegreeIdentity (submoduleCastSuccVal w) (fun c z a b => submoduleValFrameCellsData c (algebraicIndependentAlgebraic z a b)) (inlCons 0 w) (inlCons 1 w) := by
  rw [@elim_gt_sum_product_formulas Val.aevalEqZeroSValid]
  refine sum_congr rfl fun γ _ => Fintype.sum_equiv (toFunInvFunTermLift 𝓛) _ _ fun u => ?_
  simp only [term, arg_inl_eq_cast_succ]
  rfl

def ValGoodCondition (𝓛 : MatrixSubmoduleSrcData) (x sc termTermLift : ℕ) : Prop :=
  @StarCastGtCondition Val.aevalEqZeroSValid _ _ _ sc termTermLift fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (y : BinaryVector 𝓛.T → Fin 𝓛.k₀ ⊕ Ci 𝓛 → F) =>
    adjoinEqTop (P.good (fun g k => y g (.inl k)) ∧ (fun g k => y g (.inr k)) = submodule_card_power_estimates (P.card_bound_card_condition fun g k => y g (.inl k)))

lemma submodule_card_iff_inl {p : ShapeKindData 𝓛} {y : BinaryVector 𝓛.T → Ci 𝓛 → F} : y = submodule_card_power_estimates p ↔ ∀ g,
    (∀ c k, y g (.inl (c, k)) = p.valuationBoundCharTwoMid c g k) ∧ (∀ q t, y g (.inr (.inl (q, t))) = p.centerInvariant (g, q) t) ∧
    ∀ r, y g (.inr (.inr r)) = adjoinEqTop (p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none) := by
  refine ⟨fun h g => by subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  funext g i
  rcases i with k | k | r
  exacts [(h g).1 _ _, (h g).2.1 _ _, (h g).2.2 r]

lemma val_in_proof_exists_lift (V : Val) : Val.aevalEqZeroSValid.Le V := fun t => Empty.elim t

variable [V : Val] {submoduleValFrameCellsData : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant ⊕ Bool × 𝓛.SubalgebraValuationSubring → F) → SubmoduleAddMonoidAlgebraFrame}

lemma term_gt_term_lift (hc : ValGoodCondition 𝓛 x sc termTermLift) (hn : 𝓛.MatrixSubmoduleSubmoduleConditionCenterInvariant c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, ArgCondition s α (submoduleValFrameCellsData c)) :
    StarCastGtCondition (card (Ci 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.SubmoduleMatrixCondition + 𝓛.matrixValFrameCellsData) + 2 * (c * card 𝓛.MatrixSubmodule * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s))) (termTermLift + (𝓛.H + 1) * α)
      fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (y : BinaryVector 𝓛.T → EvalBallCondition 𝓛 ⊕ MatrixSubmoduleZMod 𝓛 ⊕ MatrixSubmoduleZModCastSuccVal 𝓛 → F) => term P submoduleValFrameCellsData (fun g k => y g (.inl k))
        (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
  obtain ⟨hSubmoduleIdentityTermLift, b1_impl, b2_impl⟩ := submodule_identity_cast_succ_val (𝓛 := 𝓛)
  obtain ⟨hTerm, l1, l2_impl⟩ := arg_inl_eq_submodule hn hb 0 0
  obtain ⟨carrierTermLift, r1, r2⟩ := arg_inl_eq_submodule hn hb 1 (.last _)
  have valuationBoundCharTwoMid := (StarCastGtCondition.lift' (val_in_proof_exists_lift V) hc).support_eq_algebra_map
    (κ := SubringCastSuccVal 𝓛) (Sum.elim (fun k => .inl (.inr (.inl (.inl k)))) .inr)
  have cells := StarCastGtCondition.inl_mem_inr fun c => ((hB c).eval_eq_zero_isomorphic fun _ : GoodCardBoundSubmoduleSrcData 𝓛 x => ()).support_eq_algebra_map (submonoidEndSubring c)
  have inlGt := valuationBoundCharTwoMid.mul ((StarCastGtCondition.subring_linear_map (matrix_in_proof_add_bound.mul (matrix_in_proof_add_bound.mul b1_impl l1) r1)).mul cells)
  refine (StarCastGtCondition.elim inlGt (fun P y => submodule_card_power_estimates (P.card_bound_card_condition fun g k => y g (.inr (.inl (.inl k))))) fun P y b => ?_).mono
    (by simp only [Fintype.card_fin]; omega) (by simp) fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hg : P.good (fun g k => y g (.inr (.inl (.inl k)))) ∧ b = submodule_card_power_estimates (P.card_bound_card_condition fun g k => y g (.inr (.inl (.inl k))))
  · obtain ⟨hg, rfl⟩ := hg
    have e : (fun g => Sum.elim (y g) (submodule_card_power_estimates (P.card_bound_card_condition fun g k => y g (.inr (.inl (.inl k)))) g)) =
        argInl (P.card_bound_card_condition (comapDistinct fun g k => y g (.inr (.inl k)))) (fun g k => y g (.inl k))
          (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    have hg' : P.good (comapDistinct fun g k => y g (.inr (.inl k))) := hg
    rw [one_identity_equivalence_loc ⟨hg, rfl⟩, one_identity_equivalence_loc rfl, term, one_identity_equivalence_loc hg', e, b2_impl, l2_impl _ (P.ok _ hg'), r2 _ (P.ok _ hg')]
    simp only [congrFun e, one_mul]
  · rw [value_eq_zero_convex_hull_perimeters hg, zero_mul]
    by_cases h : b = submodule_card_power_estimates (P.card_bound_card_condition fun g k => y g (.inr (.inl (.inl k))))
    · have hg' : ¬ P.good (comapDistinct fun g k => y g (.inr (.inl k))) := fun h' => hg ⟨h', h⟩
      rw [term, value_eq_zero_convex_hull_perimeters hg']
      simp only [zero_mul, mul_zero]
    · rw [value_eq_zero_convex_hull_perimeters h, zero_mul]

lemma inr_gt_term_lift (𝓛 : MatrixSubmoduleSrcData) : ArgCondition (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.MatrixSubmodule + 𝓛.matrixValFrameCellsData)) 𝓛.T
    fun y : BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof ⊕ EvalBallCondition 𝓛 → F =>
      adjoinEqTop ((fun g k => y g (.inr k)) = fun g (k : EvalBallCondition 𝓛) => 𝓛.submoduleCenterInvariant (fun g i => y g (.inl i)) (g, k.1) k.2) := by
  refine ((StarCastGtCondition.lift' (val_in_proof_exists_lift V) (inr_gt_sparse_compaction 𝓛.ε (𝓛.MatrixSubmodule ⊕ Fin 𝓛.matrixValFrameCellsData) fun _ => True)).support_eq_algebra_map
    (Sum.map id fun k => (k.1, k.2.1))).mono (by simp) le_rfl fun _ y => propext_exacts_eq ⟨fun h => ?_, fun h g a q j => ?_⟩
  · funext g k
    simpa [MatrixSubmoduleSrcData.submoduleCenterInvariant] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [MatrixSubmoduleSrcData.submoduleCenterInvariant] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)

lemma submodule_gt_term_lift (hc : ValGoodCondition 𝓛 x sc termTermLift) (hn : 𝓛.MatrixSubmoduleSubmoduleConditionCenterInvariant c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, ArgCondition s α (submoduleValFrameCellsData c)) :
    StarCastGtCondition (card (EvalBallCondition 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.MatrixSubmodule + 𝓛.matrixValFrameCellsData) + (card (MatrixSubmoduleZMod 𝓛 ⊕ MatrixSubmoduleZModCastSuccVal 𝓛) +
             (card (Ci 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.SubmoduleMatrixCondition + 𝓛.matrixValFrameCellsData) + 2 * (c * card 𝓛.MatrixSubmodule * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s)))))) (𝓛.T + (termTermLift + (𝓛.H + 1) * α)) fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (y : BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) =>
      P.natDegreeIdentity (fun a => 𝓛.submoduleCenterInvariant y (a.1, .inr a.2)) (fun c z a b => submoduleValFrameCellsData c (algebraicIndependentAlgebraic z a b)) (𝓛.mulMemOfReal 0 y) (𝓛.mulMemOfReal 1 y) := by
  have uniformMordellCountSharpEqRoot : StarCastGtCondition _ _ fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (w : BinaryVector 𝓛.T → EvalBallCondition 𝓛 → F) =>
      P.natDegreeIdentity (submoduleCastSuccVal w) (fun c z a b => submoduleValFrameCellsData c (algebraicIndependentAlgebraic z a b)) (inlCons 0 w) (inlCons 1 w) :=
    (term_gt_term_lift hc hn hb hB).mpr_in_proof.mono le_rfl le_rfl fun P w => eval_identity_term_lift P submoduleValFrameCellsData w
  refine StarCastGtCondition.elim (((inr_gt_term_lift 𝓛).eval_eq_zero_isomorphic fun _ => ()).mul (uniformMordellCountSharpEqRoot.support_eq_algebra_map (κ := 𝓛.ValuationSubringInProof ⊕ EvalBallCondition 𝓛) .inr))
    (fun _ y g k => 𝓛.submoduleCenterInvariant y (g, k.1) k.2) fun P y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h : w = fun g k => 𝓛.submoduleCenterInvariant y (g, k.1) k.2
  · subst h; rfl
  · rw [value_eq_zero_convex_hull_perimeters h, zero_mul, zero_mul]

omit V in
lemma card_le_pow_submodule_gt_elim {k₀ A W b c T x : ℕ} (h5 : 10 ^ 8 ≤ T) (h6Impl : b ≤ T) {A' : ℕ} (hA : A ≤ A')
    (h7 : (k₀ + A' + (c + 1) * (W + 1)) * T ^ 5 ≤ x) : k₀ + A + W * b + 2 * (c * W * (T + 1) ^ 4) ≤ 10 * x * T ^ 4 := by
  have hT : 1 ≤ T := by omega
  have univPiFinset : (T + 1) ^ 4 ≤ T ^ 5 := calc
    (T + 1) ^ 4 ≤ (2 * T) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * T ^ 4 := by ring
    _ ≤ T * T ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ 5 := by ring
  have ltOfLeOfNeSubAddCancel : T ≤ T ^ 5 := Nat.le_self_pow (by omega) T
  have a1 : k₀ + A ≤ x := calc
    k₀ + A ≤ (k₀ + A' + (c + 1) * (W + 1)) * 1 := by omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (hT.trans ltOfLeOfNeSubAddCancel)).trans h7
  have a2 : W * b ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (h6Impl.trans ltOfLeOfNeSubAddCancel)).trans h7
  have a3 : c * W * (T + 1) ^ 4 ≤ x := (Nat.mul_le_mul (by nlinarith) univPiFinset).trans h7
  have a4Impl : 10 * x * 1 ≤ 10 * x * T ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hT)
  omega

omit V in
lemma derivation_alg_of_size (W matrixValFrameCellsData ratFuncSubmodule SubmoduleMatrixCondition H l c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (W + matrixValFrameCellsData) * (L * 2) + 1000 * (l + 2) * (L * 2) * (W + matrixValFrameCellsData) + (ratFuncSubmodule + (SubmoduleMatrixCondition + matrixValFrameCellsData)) * (L * 2) + (H + 1 + 1) * (W * L) + SubmoduleMatrixCondition +
      L * 2 * (SubmoduleMatrixCondition + matrixValFrameCellsData) + 2 * (c * W * L) ≤ 10 ^ 4 * L * ((c + l + H + 2) * W + (l + 2) * (ratFuncSubmodule + (SubmoduleMatrixCondition + matrixValFrameCellsData))) := by
  have := Nat.mul_le_mul_left SubmoduleMatrixCondition hL
  nlinarith [Nat.zero_le (W * L), Nat.zero_le (matrixValFrameCellsData * L), Nat.zero_le (ratFuncSubmodule * L), Nat.zero_le (SubmoduleMatrixCondition * L),
    Nat.zero_le (l * W * L), Nat.zero_le (l * matrixValFrameCellsData * L), Nat.zero_le (l * ratFuncSubmodule * L), Nat.zero_le (l * SubmoduleMatrixCondition * L),
    Nat.zero_le (H * W * L), Nat.zero_le (c * W * L)]

omit V in
lemma card_le_pow (h5 : 10 ^ 8 ≤ 𝓛.T) (h6Impl : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.MatrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (EvalBallCondition 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.MatrixSubmodule + 𝓛.matrixValFrameCellsData) + (card (MatrixSubmoduleZMod 𝓛 ⊕ MatrixSubmoduleZModCastSuccVal 𝓛) +
        (card (Ci 𝓛) + (10 * x * 𝓛.T ^ 4 + (2 ^ (𝓛.l + 1) * (𝓛.SubmoduleMatrixCondition + 𝓛.matrixValFrameCellsData) +
        2 * (c * card 𝓛.MatrixSubmodule * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) + (𝓛.H + 1) * s))))) ≤
      20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
        10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.MatrixSubmodule + (𝓛.l + 2) * card 𝓛.MatrixSubmoduleSumProductFormulas) := by
  have h1 := card_le_pow_submodule_gt_elim (A := (𝓛.H + 1) * card 𝓛.Cc) h5 h6Impl (Nat.mul_le_mul_left _ (Nat.le_succ _)) h7
  have h2 := derivation_alg_of_size (card 𝓛.MatrixSubmodule) 𝓛.matrixValFrameCellsData 𝓛.ratFuncSubmodule 𝓛.SubmoduleMatrixCondition 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
  have c1 : card (EvalBallCondition 𝓛) = (card 𝓛.MatrixSubmodule + 𝓛.matrixValFrameCellsData) * (2 ^ 𝓛.l * 2) := by simp [pow_succ]
  have c2 : card (MatrixSubmoduleZMod 𝓛 ⊕ MatrixSubmoduleZModCastSuccVal 𝓛) = 𝓛.k₀ + (𝓛.ratFuncSubmodule + (𝓛.SubmoduleMatrixCondition + 𝓛.matrixValFrameCellsData)) * (2 ^ 𝓛.l * 2) +
      (𝓛.H + 1 + 1) * (card 𝓛.MatrixSubmodule * 2 ^ 𝓛.l) := by simp [pow_succ]
  have c3Impl : card (Ci 𝓛) = (𝓛.H + 1) * card 𝓛.Cc + (card 𝓛.MatrixSubmodule * 𝓛.b + 𝓛.SubmoduleMatrixCondition) := by simp
  have ofNatCond : card 𝓛.MatrixSubmoduleSumProductFormulas = 𝓛.ratFuncSubmodule + (𝓛.SubmoduleMatrixCondition + 𝓛.matrixValFrameCellsData) := by simp
  have e : 20 * x * 𝓛.T ^ 4 = 10 * x * 𝓛.T ^ 4 + 10 * x * 𝓛.T ^ 4 := by ring
  rw [c1, c2, c3Impl, ofNatCond, e, pow_succ 2 𝓛.l, mul_add (c * card 𝓛.MatrixSubmodule)]
  omega

omit V in
lemma pow_bound_in_proof_term_lift {A W T : ℕ} (h5 : 10 ^ 8 ≤ T) (h7 : (A + (c + 1) * (W + 1)) * T ^ 5 ≤ x) :
    T + (2 * x * T ^ 2 + α) ≤ 3 * x * T ^ 2 + α := by
  have a1 : 1 * T ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (Nat.le_self_pow (by omega) T)).trans h7
  have a2 : x * 1 ≤ x * T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  nlinarith

end AtTopCondition

end
end ArithmeticProofFramework.DyadicCycleBound
