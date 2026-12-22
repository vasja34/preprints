-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.StarIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {T η : ℕ} {submoduleSubmonoidEnd Kv : Type}

abbrev ZModInlInrInlCondition (η : ℕ) (Kv : Type) := (Bool × Bool × F × BinaryVector η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev InlSortingByKeys (η : ℕ) (submoduleSubmonoidEnd Kv : Type) := BinaryVector η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ ZModInlInrInlCondition η Kv
abbrev InlInrInlCondition (η : ℕ) (submoduleSubmonoidEnd : Type) := BinaryVector η × (Bool ⊕ submoduleSubmonoidEnd) ⊕ Bool × (F × BinaryVector η) × Option (Bool × Fin η)
def inlSubmoduleSubmonoidEnd : InlInrInlCondition η submoduleSubmonoidEnd → InlSortingByKeys η submoduleSubmonoidEnd Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def elimInlInrInlCondition (x : InlSortingByKeys η submoduleSubmonoidEnd Kv → F) : Fin 3 → ((F × BinaryVector η) ⊕ F × BinaryVector η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![elimCond (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
            fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim encodeBoundMaskedFourVertexModel fun n => encodeBoundMaskedFourVertexModel (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    elimCond (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim encodeBoundMaskedFourVertexModel fun n => encodeBoundMaskedFourVertexModel (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    elimCond (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim encodeBoundMaskedFourVertexModel fun n => encodeBoundMaskedFourVertexModel (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]

lemma elim_inl_gt (q p) : CompCondition fun x : InlSortingByKeys η submoduleSubmonoidEnd Kv → F => elimInlInrInlCondition x q p := by
  have : Nonempty (InlSortingByKeys η submoduleSubmonoidEnd Kv) := ⟨.inr ((true, true, 0, 0), .inl none)⟩
  fin_cases q <;> refine elim_cond_gt ?_ ?_ ?_ ?_ p <;> rintro (j | j) <;>
    first
    | exact .exists_arithmetic_abelian_heights _
    | exact .const _
    | exact CompCondition.dite_true_dite_false_gt (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .const _
    | exact fun _ => .exists_arithmetic_abelian_heights _
    | exact fun _ => .const _
    | (rintro (_ | t); exacts [.const _, .exists_arithmetic_abelian_heights _])

variable [Fintype submoduleSubmonoidEnd] [Fintype Kv]

def InrInlConditionSortingByKeys (G : MatrixMvPolynomialMatrixZeroLocus T η) (y : BinaryVector T × InlSortingByKeys η submoduleSubmonoidEnd Kv → F) : Prop := ∀ (s : Bool) (n : F × BinaryVector η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.mv_polynomial_polynomial_steps_closed s n.2, .inr ((s, false, n), r))

lemma submodule_card_inr_inl_condition (G : MatrixMvPolynomialMatrixZeroLocus T η) :
    HasSubmoduleBound (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : BinaryVector T × InlSortingByKeys η submoduleSubmonoidEnd Kv → F => adjoinEqTop (InrInlConditionSortingByKeys G y) := by
  refine submodule_in_proof_arg_comp (submodule_gt fun s => submodule_gt fun n => submodule_gt_host
    (submodule_gt fun k => submodule_gt_arg_comp (.exists_arithmetic_abelian_heights _) (.exists_arithmetic_abelian_heights _) (.exists_arithmetic_abelian_heights (0, .inr ((s, false, n), .inl none))) fun a b _ => a ≠ 1 → b = 0)
    (submodule_gt fun r => submodule_gt_arg_comp (.exists_arithmetic_abelian_heights _) (.exists_arithmetic_abelian_heights _) (.exists_arithmetic_abelian_heights (0, .inr ((s, false, n), .inl none))) fun a b _ => a = b)) ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

lemma inl_gt_elim_inl (G : MatrixMvPolynomialMatrixZeroLocus T η) (m : (EncodeBoundElimCharTwoMid T η → Bool ⊕ submoduleSubmonoidEnd → F) → Bool → EncodeBoundElimCharTwoMid T η → BinaryVector η) (ok : ∀ c, RangeRenaming c → G.SubringLamCondition c (m c))
    (x : BinaryVector T → BinaryVector η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : submoduleBoth x = ∑ u : BinaryVector T → ZModInlInrInlCondition η Kv → F,
      (adjoinEqTop ((fun s (p : EncodeBoundElim T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.valuationBoundCharTwoMid (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          RangeRenaming fun (j : EncodeBoundElimCharTwoMid T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, adjoinEqTop (InrInlConditionSortingByKeys G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      submoduleSparseCompaction fun g p => elimInlInrInlCondition (Sum.elim (x g) (u g)) p.1 p.2 := by
  simp only [submoduleBoth, submoduleSparseCompaction, range_renaming_identity_tag_zero fun p : EncodeBoundElimCharTwoMid T η × _ => x p.1.1 (p.1.2, p.2), Fin.prod_univ_three, elimInlInrInlCondition, Matrix.cons_val,
    elim_cond_identity, prod_identity, mul_identity_tactic_sign_type, InrInlConditionSortingByKeys, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  generalize hc : (fun (j : EncodeBoundElimCharTwoMid T η) t => x j.1 (j.2, .inl t)) = c
  have hc' : ∀ g j t, x g (j, .inl t) = c (g, j) t := fun g j t => congrFun₂ hc (g, j) t
  simp only [hc']
  let v : EncodeBoundElimCharTwoMid T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → EncodeBoundElim T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.valuationBoundCharTwoMid c (m c) s p) (valuationStrictBound (ClosedAppSubAppData c) (G.evalEqUniv c (m c) s) v p)
  refine (submoduleSubmoduleGtSlotsIdle.sum_eq_count_p (fun g p => cond p.1.2.1 (G.charTwo p.1.1 (full p.1.1) g p.1.2.2) (full p.1.1 (g, p.1.2.2)) p.2)
    fun u => ?_).symm
  have key := fun h : RangeRenaming c => MatrixMvPolynomialMatrixZeroLocus.elim_identity_char_two_mid h (ok c h) v fun s p k => u p.1 ((s, false, p.2), .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z, w⟩, H⟩
    have e' : ∀ s g n t, u g ((s, false, n), .inl t) = G.valuationBoundCharTwoMid c (m c) s (g, n) t := fun s g n => congrFun₃ e s (g, n)
    simp only [w, e'] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s p n => funext fun k => z p.1 s p.2 k n, H.1.1, H.1.2, H.2⟩
    have e3Impl : ∀ s g n r, u g ((s, false, n), r) = full s (g, n) r := by
      rintro s g n (t | k)
      exacts [e' s g n t, congrFun₂ (e1 s) (g, n) k]
    refine ⟨funext₂ ?_, h, e2⟩
    rintro g ⟨⟨s, _ | _, n⟩, r⟩
    exacts [e3Impl s g n r, (w g s n r).trans (e3Impl ..)]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H1, H2, H3Impl⟩ := (key h).2 ⟨fun _ => rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun g s n k a => congrFun (z s (g, n) a) k, fun _ _ _ _ => rfl⟩, ⟨H1, H2⟩, H3Impl⟩

lemma card_in_proof_card_col_condition (hc : CardColCondition) (submoduleSubmonoidEnd Kv : Type) [Fintype submoduleSubmonoidEnd] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card submoduleSubmonoidEnd + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    SubmoduleCardConditionBoxEmpty (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (submoduleBoth (T := T) (J := BinaryVector η) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleSparseCompaction (Q := Fin 3) (J := (F × BinaryVector η) ⊕ F × BinaryVector η) (submoduleSubmonoidEnd := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := decide_eq_decide_inj_eq h1
  obtain ⟨m, ok, hm⟩ := G.submodule_gt_valuation_bound hc submoduleSubmonoidEnd (by omega) h2
  have inlGt := hm (BinaryVector T × InlInrInlCondition η submoduleSubmonoidEnd) (fun y j t => y (j.1, .inl (j.2, t))) (fun y s p t => y (p.1, .inr (s, p.2, t)))
    (fun _ _ => .exists_arithmetic_abelian_heights _) fun _ _ _ => .exists_arithmetic_abelian_heights _
  have hx : card (InlInrInlCondition η submoduleSubmonoidEnd) < x := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
    have a : card submoduleSubmonoidEnd + T ≤ (card submoduleSubmonoidEnd + T) ^ 5 := Nat.le_self_pow (by omega) _
    have b : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    generalize 2 ^ η = n, (card submoduleSubmonoidEnd + T) ^ 5 = y at *
    nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n hT, Nat.zero_le (n * card submoduleSubmonoidEnd)]
  have aevalMemSubmodule := ((StarCastGtCondition.sub_polynomial_matrix_congruence (I := Unit) hT (fun _ => submodule_in_proof_arg_comp inlGt (by nlinarith [Nat.mul_le_mul_right (2 ^ T) h3])) hx h4).support_eq_algebra_map
    (inlSubmoduleSubmonoidEnd (Kv := Kv))).mul (StarCastGtCondition.subring_linear_map (prod_gt_arg_tag (submodule_card_inr_inl_condition (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv) G)))
  refine ⟨ZModInlInrInlCondition η Kv, inferInstance, _, fun y p => elimInlInrInlCondition y p.1 p.2, ?_, aevalMemSubmodule,
    fun y => (SignTypeExactsCondition.adjoin_eq_top _).mul (SignTypeExactsCondition.inl_mem_inr fun _ => SignTypeExactsCondition.adjoin_eq_top _), fun p => elim_inl_gt _ _, inl_gt_elim_inl G m ok⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

theorem card_in_proof_inr_inl_condition (hc : CardColCondition) (T N : ℕ) (J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (hJImpl : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card submoduleSubmonoidEnd + T) ^ 8 ≤ 2 ^ T) :
    SubmoduleCardConditionBoxEmpty (100 * N * (card Kv + (card submoduleSubmonoidEnd + T) ^ 12)) (N * (card submoduleSubmonoidEnd + T) ^ 10) (100 * N * (card Kv + card submoduleSubmonoidEnd + T))
      (submoduleBoth (T := T) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleSparseCompaction (Q := Fin 3) (J := Fin (16 * N)) (submoduleSubmonoidEnd := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h1
  obtain ⟨η, e1, e2⟩ : ∃ η, N < 2 ^ η ∧ 2 ^ η ≤ 2 * N := ⟨Nat.log 2 N + 1, Nat.lt_pow_succ_log_self one_lt_two N, by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega⟩
  generalize hy : card submoduleSubmonoidEnd + T = y at h2 ⊢
  have y1_impl : 10 ^ 8 ≤ y := by omega
  have hPowEqPowMulInrInlCondition : y ≤ y ^ 8 := Nat.le_self_pow (by omega) _
  have e3Impl : T / 2 + 1 ≤ η := ((Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt e1)).le
  have e4 : η < T := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith [Nat.mul_le_mul_left N (y1_impl.trans hPowEqPowMulInrInlCondition)])
  have e5 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 :=
    calc 10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
      _ = N * (2 * 10 ^ 16 * y ^ 5) := by ring
      _ ≤ N * (y ^ 3 * y ^ 5) := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left y1_impl 3)
      _ = _ := by ring
  have H := ((embedding_nonempty_of_card_le_sorting_by_keys (J' := BinaryVector η) (hJImpl.trans (by simpa using e1.le))).trans
    (card_in_proof_card_col_condition hc submoduleSubmonoidEnd Kv hT e3Impl e4.le (hy ▸ e5) h2)).trans
    (embedding_nonempty_of_card_le_extend (J' := Fin (16 * N)) (powLtPowIffRight := Fin T) (by simp; omega) (by simp; omega))
  have t : ∀ a, N * y ^ 8 * T ^ a ≤ N * y ^ (8 + a) := fun a => by
    rw [pow_add, mul_assoc]
    gcongr
    omega
  have hPowEqLeSelfPowInrInlCondition : y ≤ y ^ 12 := Nat.le_self_pow (by omega) _
  refine H.mono ?_ (by simpa using t 2) ?_
  · have a : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := t 4
    have b : 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 2 * N * (2 * card Kv + 2 * y ^ 12) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * y ^ 12 := Nat.mul_le_mul hN (by omega)
    rw [mul_assoc 4]
    generalize N * y ^ 8 * T ^ 4 = p, 2 ^ η * (2 * card Kv + 2 * η + 1) = q, y ^ 12 = z at a b c ⊢
    nlinarith [Nat.zero_le (N * card Kv)]
  · have b : 2 ^ η * (2 * η + 1 + card Kv) ≤ 2 * N * (2 * T + card Kv) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * T := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le (N * card Kv), Nat.zero_le (N * card submoduleSubmonoidEnd)]

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
