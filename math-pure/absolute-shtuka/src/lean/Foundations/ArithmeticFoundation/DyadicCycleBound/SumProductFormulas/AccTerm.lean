-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CutOutInWeight
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AddIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical AbsProdMapDomainRingHomTheory
open Fintype (card)
noncomputable section

structure FamElimInrDepNilData (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev BsImpl (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X Bl : Type} {J z : ℕ}
def FamElimInrDepNilData.signType (B : FamElimInrDepNilData X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def FamElimInrDepNilData.term (B : FamElimInrDepNilData X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : BsImpl J z → SubmoduleAddMonoidAlgebraFrame :=
  Sum.elim (fun j => (B.t j x : SubmoduleAddMonoidAlgebraFrame) * mono i (1, -B.h j)) fun o =>
    o.elim (adjoinEqTop (I x)) fun d => mono i (B.signType lo hi d.1 d.2 x)
def FamElimInrDepNilData.Spec (B : FamElimInrDepNilData X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (adjoinEqTop (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma abs_div_abs_of_pos {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at h
  have h' : |(E : ℚ)| * 2 ^ acc ≤ 2 ^ z * 2 ^ acc :=
    h.trans (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
  exact_mod_cast le_of_mul_le_mul_right h' (by positivity)

theorem exists_valuation_condition_spec {I : X → Prop} {_ : DecidablePred I} {ValuationCondition : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : MvPolynomialHouseExpHouseData (fun x => if I x then 1 else 0) ValuationCondition J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : FamElimInrDepNilData X J z, (∀ j, ValuationCondition (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, h, E, Z, ht, hx⟩ := h
  choose contDiffAtInProof hE using fun x => exp_bound_labelled_tensors (abs_div_abs_of_pos (hx x).2.1 hz)
  choose derivationAccTerm hZImpl using fun x => exp_bound_labelled_tensors (hx x).2.2
  have hEImpl : ∀ x, ∑ k, ((contDiffAtInProof x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = E x / 2 ^ lo := fun x => by
    rw [hE x, Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  have hZ' : ∀ x, ∑ k, ((derivationAccTerm x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * Z x := fun x => by
    rw [hZImpl x, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_left_comm]
  refine ⟨⟨t, h, fun c k x => cond c (derivationAccTerm x k) (contDiffAtInProof x k)⟩, fun j => (ht j).1, fun j => (ht j).2, fun x => ?_⟩
  simp only [Bool.cond_true, Bool.cond_false, hEImpl, hZ']
  refine ⟨?_, (hx x).2.1⟩
  rw [← (hx x).1, indep_in_proof_tactic_sign_type]
  split_ifs with hI <;> simp [hI]

def mulEqZero [Fintype Bl] (st : Bl → BsImpl J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def CharZeroConditionAccTerm [Fintype Bl] (κ : ℕ) (s : ThreeSymbols) (st : Bl → BsImpl J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ mulEqZero st 2 = 0 ∧ mulEqZero st 0 ≤ κ ∧ mulEqZero st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ mulEqZero st 2 = 0 ∧ mulEqZero st 0 ≤ κ ∧ κ < mulEqZero st 1)
      ((∀ b j, st b ≠ .inl j) ∧ mulEqZero st 1 = 0 ∧ κ < mulEqZero st 0)
def FamElimInrDepNilData.matrixNeNatAbs [Fintype Bl] (B : FamElimInrDepNilData X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : Bl → X) (s : ThreeSymbols) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ st : Bl → BsImpl J z, adjoinEqTop (CharZeroConditionAccTerm κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def InrInlConditionAccTerm (c : Fin 3) (s : BsImpl J z) : Prop := ∃ k, s = .inr (some (c, k))
private def InlInrConditionAccTerm (s : BsImpl J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ InrInlConditionAccTerm 1 s
private def InrConditionAccTerm (s : BsImpl J z) : Prop := s ≠ .inr none ∧ ¬ InrInlConditionAccTerm 2 s

section values
variable {B : FamElimInrDepNilData X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def FamElimInrDepNilData.oneInProof (B : FamElimInrDepNilData X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma term_eq_pow_acc_term (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [FamElimInrDepNilData.term, search_procedure_mv_polynomial, dep_mem_finsupp_add_monoid_algebra_sign_type, submodule_eq_z_add_monoid_algebra_sign_type, mul_comm]
private lemma term_identity_acc_term (x : X) : ev (B.term lo hi i I x (.inr none)) = adjoinEqTop (I x) := some_eq _
private lemma term_eq_pow (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [FamElimInrDepNilData.term, FamElimInrDepNilData.signType, dep_mem_finsupp_add_monoid_algebra_sign_type]
private lemma term_eq_pow_sum_product_formulas (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  rw [← zpow_natCast, Nat.cast_add, ← neg_neg ((hi : ℤ) + k.1)]
  exact dep_mem_finsupp_add_monoid_algebra_sign_type _
private lemma term_eq_pow_private (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [FamElimInrDepNilData.term, FamElimInrDepNilData.signType, dep_mem_finsupp_add_monoid_algebra_sign_type]

private lemma sum_eq_inl_acc_term (f : BsImpl J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma term_eq_cond (x : X) (v : Bool) :
    ∑ s, adjoinEqTop (v = decide (InrInlConditionAccTerm 0 s)) * (adjoinEqTop (InlInrConditionAccTerm s) * ev (B.term lo hi i I x s)) =
      cond v (B.oneInProof lo x) (adjoinEqTop (I x) - B.oneInProof lo x) := by
  rw [sum_eq_inl_acc_term]
  simp only [term_eq_pow_acc_term, term_identity_acc_term, term_eq_pow, term_eq_pow_sum_product_formulas, term_eq_pow_private]
  cases v <;> simp [InrInlConditionAccTerm, InlInrConditionAccTerm, FamElimInrDepNilData.oneInProof, sub_eq_add_neg]

private lemma inr_condition_eq_cond (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, adjoinEqTop (v = decide (InrInlConditionAccTerm 0 s)) * (adjoinEqTop (InrConditionAccTerm s) * ev (B.term lo hi i I x s)) =
      cond v (B.oneInProof lo x) (adjoinEqTop (I x) - B.oneInProof lo x) := by
  rw [sum_eq_inl_acc_term, (h.2 x).1, add_right_comm (∑ j, (2 : ℚ) ^ B.h j * B.t j x)]
  simp only [term_eq_pow_acc_term, term_identity_acc_term, term_eq_pow, term_eq_pow_sum_product_formulas, term_eq_pow_private]
  cases v <;> simp [InrInlConditionAccTerm, InrConditionAccTerm, FamElimInrDepNilData.oneInProof]

private lemma term_in_proof_bs_impl (x : X) {s : BsImpl J z} (hs : InrInlConditionAccTerm 1 s) : AddMonoidAlgebraConditionAddMonoidAlgebraFrame hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  exact ⟨B.dg true k x * 2 ^ k.1, by rw [term_eq_pow_sum_product_formulas, zpow_natCast, pow_add]; push_cast; ring⟩

private lemma term_in_proof_sum_product_formulas (h : B.Spec lo hi acc I) (x : X) (s : BsImpl J z) :
    AddMonoidAlgebraConditionAddMonoidAlgebraFrame (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), AddMonoidAlgebraConditionAddMonoidAlgebraFrame (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    dest_zpow_add ⟨B.dg false k x, mul_comm _ _⟩ (by omega)
  rcases s with j | _ | ⟨c, k⟩
  · exact dest_zpow_add ⟨_, term_eq_pow_acc_term x j⟩ (h.1 j).1
  · exact term_identity_acc_term (B := B) x ▸ dest_zpow_add (exacts_in_proof _) (by omega)
  · fin_cases c
    · exact term_eq_pow (B := B) x k ▸ hE k
    · exact dest_zpow_add (term_in_proof_bs_impl x ⟨k, rfl⟩) (by omega)
    · simpa [term_eq_pow_private] using some_in_proof_add_identity some_in_proof (hE k)

private lemma term_in_proof_acc_term (x : X) (s : BsImpl J z) : CoeffSupportCondition i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (CoeffSupportCondition.nat_abs_mv_polynomial _).mul (mono_in_proof_add_monoid_algebra_sign_type _ le_rfl i.lt_succ_self)
  · exact (SignTypeExactsCondition.adjoin_eq_top _).ep_impl
  · exact mono_in_proof_add_monoid_algebra_sign_type _ le_rfl i.lt_succ_self

variable [Fintype Bl] {κ : ℕ}

private lemma term_in_proof_private (x : Bl → X) (s : ThreeSymbols) : ev (B.matrixNeNatAbs lo hi i κ I x s) =
    ∑ st : Bl → BsImpl J z, adjoinEqTop (CharZeroConditionAccTerm κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) :=
  (coeff_sum_identity _ _).trans (sum_congr rfl fun st _ => by rw [← ev, search_procedure_mv_polynomial, some_eq, coeff_identity_add_identity])

private lemma unfold_eq_in_proof_acc_term (st : Bl → BsImpl J z) (c : Fin 3) : mulEqZero st c = #{b | InrInlConditionAccTerm c (st b)} := by
  unfold mulEqZero InrInlConditionAccTerm
  congr

private lemma sum_eq_mul_acc_term (w : ℕ → Prop) (L : BsImpl J z → Prop) (g : Bl → BsImpl J z → ℚ) :
    ∑ st : Bl → BsImpl J z, adjoinEqTop ((∀ b, L (st b)) ∧ w (mulEqZero st 0)) * ∏ b, g b (st b) =
      ∑ S : Bl → Bool, adjoinEqTop (w #{b | S b = true}) *
        ∏ b, ∑ s, adjoinEqTop (S b = decide (InrInlConditionAccTerm 0 s)) * (adjoinEqTop (L s) * g b s) := by
  simp only [← sum_identity_cond_false, prod_mul_distrib, prod_identity, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (adjoinEqTop (w _) : ℚ), sum_identity_bool, decide_eq_true_eq]
  rw [← mul_identity_tactic_sign_type, mul_assoc, unfold_eq_in_proof_acc_term]

private lemma iff_acc {st : Bl → BsImpl J z} {c : Fin 3} : mulEqZero st c = 0 ↔ ∀ b, ¬ InrInlConditionAccTerm c (st b) := by
  simp [mulEqZero, InrInlConditionAccTerm]

private lemma cond_strict_bound (x : Bl → X) : ev (B.matrixNeNatAbs lo hi i κ I x (some false)) =
    ∑ S : Bl → Bool, adjoinEqTop (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.oneInProof lo (x b)) (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)) := by
  simp only [← term_eq_cond (hi := hi) (i := i)]
  rw [term_in_proof_private, ← sum_eq_mul_acc_term (κ < ·) InlInrConditionAccTerm fun b => fun s => ev (B.term lo hi i I (x b) s)]
  refine sum_congr rfl fun st _ => congrArg (· * _) (propext_exacts_eq ?_)
  simp only [CharZeroConditionAccTerm, Option.elim, Bool.cond_false, iff_acc, InlInrConditionAccTerm, forall_and, and_assoc]

private lemma cond_bound (h : B.Spec lo hi acc I) (x : Bl → X) :
    ev (B.matrixNeNatAbs lo hi i κ I x none) + ev (B.matrixNeNatAbs lo hi i κ I x (some true)) =
    ∑ S : Bl → Bool, adjoinEqTop (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.oneInProof lo (x b)) (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)) := by
  simp only [← inr_condition_eq_cond (i := i) h]
  rw [term_in_proof_private, term_in_proof_private, ← sum_eq_mul_acc_term (· ≤ κ) InrConditionAccTerm fun b => fun s => ev (B.term lo hi i I (x b) s),
    ← sum_add_distrib]
  refine sum_congr rfl fun st _ => ?_
  rw [← add_mul]
  congr 1
  simp only [CharZeroConditionAccTerm, Option.elim, Bool.cond_true, iff_acc, InrConditionAccTerm, forall_and, and_assoc, ← not_le]
  by_cases h1 : mulEqZero st 1 ≤ κ <;> simp [h1, -not_le]

private lemma sum_identity_acc_term (h : B.Spec lo hi acc I) (x : Bl → X) :
    ∑ s, ev (B.matrixNeNatAbs lo hi i κ I x s) = adjoinEqTop (∀ b, I (x b)) := by
  rw [sum_over_three_symbols, ← add_assoc, cond_bound h, cond_strict_bound, ← sum_add_distrib]
  have honeImpl : ∀ n : ℕ, (adjoinEqTop (n ≤ κ) + adjoinEqTop (κ < n) : ℚ) = 1 := fun n => by
    by_cases hn : n ≤ κ <;> simp [hn, ← not_le]
  simp only [← add_mul, honeImpl, one_mul]
  rw [sum_identity_cond_false fun b v => cond v (B.oneInProof lo (x b)) (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)), ← prod_identity]
  simp

private lemma card_acc (h : B.Spec lo hi acc I) (x : Bl → X) :
    |ev (B.matrixNeNatAbs lo hi i κ I x (some false))| ≤ 2 ^ (2 * card Bl) / 2 ^ (acc * κ) := by
  let g : Bl → ThreeSymbols → ℚ := fun b s => s.elim (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)) fun c => cond c 0 (B.oneInProof lo (x b))
  have hg : ∀ b, ∑ t, g b t = adjoinEqTop (I (x b)) := fun b => by simp [g]
  have hS := cond_in_proof_add_identity (fun S => adjoinEqTop (κ < #{b | S b = true})) g
  simp only [decide_eq_true_eq, hg] at hS
  rw [cond_strict_bound]
  refine (hS.symm ▸ card_div_le_one g (fun b => ?_) fun b => (h.2 (x b)).2 :)
  rw [hg]
  by_cases hI : I (x b) <;> simp [hI]

private lemma card_in_proof_acc_term (h : B.Spec lo hi acc I) (x : Bl → X) (s : ThreeSymbols) {n : ℕ}
    (hn : ∀ st : Bl → BsImpl J z, CharZeroConditionAccTerm κ s st → n ≤ mulEqZero st 1) :
    AddMonoidAlgebraConditionAddMonoidAlgebraFrame (hi * n - lo * card Bl) (ev (B.matrixNeNatAbs lo hi i κ I x s)) := by
  rw [term_in_proof_private]
  refine sum_membership_add_identity fun st _ => ?_
  by_cases hst : CharZeroConditionAccTerm κ s st
  swap
  · rw [value_eq_zero_convex_hull_perimeters hst, zero_mul]
    exact some_in_proof
  have hfac : ∀ b, AddMonoidAlgebraConditionAddMonoidAlgebraFrame ((if InrInlConditionAccTerm 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
    intro b
    split_ifs with hb
    · exact dest_zpow_add (term_in_proof_bs_impl _ hb) (by omega)
    · exact zero_sub (lo : ℤ) ▸ term_in_proof_sum_product_formulas h _ _
  rw [one_identity_equivalence_loc hst, one_mul]
  refine dest_zpow_add (sum_mem_prod_add_identity univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm _ (lo : ℤ), mul_comm _ (hi : ℤ)]
  gcongr
  exact unfold_eq_in_proof_acc_term st 1 ▸ hn st hst
end values

theorem term_sum_in_proof [Fintype Bl] {B : FamElimInrDepNilData X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : AddMonoidAlgebraData} (h1 : p.e + 2 * card Bl ≤ acc * κ) (h2 : lo * card Bl ≤ p.b) (h3 : p.ζ + lo * card Bl ≤ hi * κ)
    (x : Bl → X) (h4 : ∀ s, idealEqLog D (B.matrixNeNatAbs lo hi i κ I x s) ≤ 2 ^ p.m) :
    ConstVarSaturationData D i p (∀ b, I (x b)) (B.matrixNeNatAbs lo hi i κ I x) where
  ep_impl _ := CoeffSupportCondition.mpr_in_proof fun _ _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (CoeffSupportCondition.inl_mem_inr fun _ _ => term_in_proof_acc_term _ _)
  sum := sum_identity_acc_term h x
  small := (card_acc h x).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
    exact pow_le_pow_right₀ one_le_two h1)
  pole := by
    have : (lo : ℤ) * card Bl ≤ p.b := by exact_mod_cast h2
    exact dest_zpow_add (card_in_proof_acc_term h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith)
  div := by
    have : (p.ζ : ℤ) + lo * card Bl ≤ hi * κ := by exact_mod_cast h3
    exact dest_zpow_add (card_in_proof_acc_term h x _ fun _ hst => hst.2.2.2.le) (by linarith)
  norm := h4

end
end ArithmeticProofFramework.DyadicCycleBound
