-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AddIdentity
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.Box

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical AbsProdMapDomainRingHomTheory
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def CutOutInWeightCondition {U : Type} [Fintype U] (σ : ℕ) (st : U → ThreeSymbols) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem hsplit_map {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : AddMonoidAlgebraData) (ℓ : Y → ℚ) (I : Y → U → Prop)
    (g : Y → U → ThreeSymbols → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (valuationWithZeroCutOutInWeight : ∀ y, AddMonoidAlgebraConditionAddMonoidAlgebraFrame (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = adjoinEqTop (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      AddMonoidAlgebraConditionAddMonoidAlgebraFrame (-p.b) (g y u (some false)) ∧ AddMonoidAlgebraConditionAddMonoidAlgebraFrame p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.SignIdentityWittVectorCondition h (card U) σ) :
    CoreCondition (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, adjoinEqTop (I y u))
      (∑ y, ℓ y * ∑ st : U → ThreeSymbols, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u)) := by
  set condFalseCutOutInWeight : Y → ℚ := fun y => ∑ st : U → ThreeSymbols, adjoinEqTop (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set condFalse : Y → ℚ := fun y => ∑ st : U → ThreeSymbols,
    adjoinEqTop (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, (∏ u, adjoinEqTop (I y u) : ℚ) =
      ∑ st : U → ThreeSymbols, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u) + condFalseCutOutInWeight y + condFalse y := fun y => by
    simp only [condFalseCutOutInWeight, condFalse, ← sum_add_distrib, ← add_mul, ← fun u => (hg y u).1, ← sum_identity_cond_false]
    refine sum_congr rfl fun st _ => ?_
    rw [CutOutInWeightCondition, ← add_identity_sum_product_formulas fun b => #{u | st u = some b}, one_mul]
  have hE : ∀ y, |condFalseCutOutInWeight y| ≤ 1 / 2 ^ h := fun y => by
    refine (card_div_le_one (g y) (fun u => ?_) fun u => (hg y u).2.1).trans ?_
    · rw [(hg y u).1]
      by_cases hI : I y u <;> simp [hI]
    · rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
      exact pow_le_pow_right₀ one_le_two hp.1
  have hZImpl : ∀ y, AddMonoidAlgebraConditionAddMonoidAlgebraFrame h (condFalse y) := fun y => sum_membership_add_identity fun st _ => by
    by_cases hst : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
    · rw [one_identity_equivalence_loc hst, one_mul]
      refine dest_zpow_add (card_in_proof_add_identity (g y) (fun u => (hg y u).1 ▸ exacts_in_proof _) (fun u => (hg y u).2.2.1)
        (fun u => (hg y u).2.2.2) st hst.2) ?_
      have : (h : ℤ) + p.b * card U ≤ p.ζ * σ := by exact_mod_cast hp.2
      linarith
    · rw [value_eq_zero_convex_hull_perimeters hst, zero_mul]
      exact some_in_proof
  obtain ⟨z, hz⟩ : AddMonoidAlgebraConditionAddMonoidAlgebraFrame 0 (∑ y, ℓ y * condFalse y) :=
    sum_membership_add_identity fun y _ => dest_zpow_add (zpow_add_two_ne_zero (valuationWithZeroCutOutInWeight y) (hZImpl y)) (by omega)
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  simp only [hsplit, mul_add, sum_add_distrib, hz]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_right]
  calc |∑ y, ℓ y * condFalseCutOutInWeight y| ≤ ∑ y, |ℓ y| * (1 / 2 ^ h) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE y) (abs_nonneg _))
    _ ≤ 2 ^ c * (1 / 2 ^ h) := by rw [← sum_mul]; gcongr
    _ ≤ 1 / 2 ^ s := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
        exact pow_le_pow_right₀ one_le_two hc

private lemma prod_le_pow_cut_out_in_weight {U : Type} [Fintype U] {m u σ : ℕ} (g : U → ThreeSymbols → SubmoduleAddMonoidAlgebraFrame) (hg : ∀ v t, idealEqLog D (g v t) ≤ 2 ^ m)
    (hU : card U ≤ u) : idealEqLog D (∑ st : U → ThreeSymbols, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) :=
  calc _ ≤ ∑ st : U → ThreeSymbols, ∏ v, idealEqLog D (g v (st v)) :=
        (sum_bound_sum_product_formulas _ _).trans (sum_le_sum fun st _ => mul_le_card.trans
          ((mul_le_of_le_one_left (value_nonneg _ _) (one_bound_add_monoid_algebra_sign_type _)).trans (prod_bound _ _)))
    _ = ∏ v, ∑ t, idealEqLog D (g v t) := sum_identity_cond_false fun v t => idealEqLog D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := by
        refine prod_le_prod₀ (fun v _ => sum_nonneg fun t _ => value_nonneg _ _) fun v _ => ?_
        rw [sum_over_three_symbols, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos : (0 : ℝ) < 2) m]
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem sum_congr_le_rfl_map {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : AddMonoidAlgebraData} (L : Y → SubmoduleAddMonoidAlgebraFrame) (I : Y → U → Prop)
    (g : Y → U → ThreeSymbols → SubmoduleAddMonoidAlgebraFrame) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i) (hL : ∀ y, CoeffSupportCondition 0 i (L y))
    (hn : ∑ y, idealEqLog D (L y) ≤ 2 ^ c) (hg : ∀ y u, ConstVarSaturationData D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.SignIdentityWittVectorCondition h u σ) :
    CoreCondition (2 / 2 ^ s) (comapBoundZeroLeOneLe H i (∑ y, L y * ∏ u, adjoinEqTop (I y u)))
      (comapBoundZeroLeOneLe H (i + 1) (∑ y, L y * ∑ st : U → ThreeSymbols, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u))) := by
  have hLeadDistinct : ∀ b : Y → SubmoduleAddMonoidAlgebraFrame, (∀ y, CoeffSupportCondition i (i + 1) (b y)) →
      comapBoundZeroLeOneLe H i (∑ y, L y * b y) = ∑ y, comapBoundZeroLeOneLe H i (L y) * ev (b y) := fun b hb =>
    (coeff_sum_identity _ _).trans (sum_congr rfl fun y _ => coeff_sum_identity_sum_product_formulas (finsupp_iff_add_monoid_algebra_sign_type le_rfl) (hb y))
  have hep : ∀ y, CoeffSupportCondition i (i + 1) (∑ st : U → ThreeSymbols, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u)) := fun y =>
    CoeffSupportCondition.mpr_in_proof fun st _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (CoeffSupportCondition.inl_mem_inr fun v _ => (hg y v).ep_impl _)
  have logHeightLeFinrank : ∀ y, ev (∑ st : U → ThreeSymbols, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u)) =
      ∑ st : U → ThreeSymbols, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, ev (g y u (st u)) := fun y =>
    (coeff_sum_identity _ _).trans (sum_congr rfl fun st _ => by rw [← ev, search_procedure_mv_polynomial, some_eq, coeff_identity_add_identity])
  have hℓ : ∑ y, |comapBoundZeroLeOneLe H i (L y)| ≤ 2 ^ c := by
    have : ∑ y, (|comapBoundZeroLeOneLe H i (L y)| : ℝ) ≤ 2 ^ c := (sum_le_sum fun y _ => sub_pos_coeff_sum_le hi (hL y)).trans hn
    exact_mod_cast this
  have hA := hsplit_map (s := s) p (fun y => comapBoundZeroLeOneLe H i (L y)) I (fun y v t => ev (g y v t)) hℓ
    (fun y => dest_zpow_add (coeff_sum_sub_pos hi (hL y)) (neg_le_neg (Int.ofNat_le.2 h0)))
    (fun y v => ⟨(hg y v).sum, (hg y v).small, (hg y v).pole, (hg y v).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hT : CoreCondition (1 / 2 ^ s) (comapBoundZeroLeOneLe H i (∑ y, L y * ∑ st : U → ThreeSymbols, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u)))
      (comapBoundZeroLeOneLe H (i + 1) (∑ y, L y * ∑ st : U → ThreeSymbols, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g y u (st u))) := by
    refine trunc (D := D) (c := c + u * (p.m + 2))
      (CoeffSupportCondition.mpr_in_proof fun y _ => ((hL y).mono le_rfl i.le_succ).mul ((hep y).mono i.zero_le le_rfl)) ?_ (hc.trans h1)
    calc _ ≤ ∑ y, idealEqLog D (L y) * 2 ^ (u * (p.m + 2)) :=
          (sum_bound_sum_product_formulas _ _).trans (sum_le_sum fun y _ => mul_le_card.trans (mul_le_mul_of_nonneg_left
            (prod_le_pow_cut_out_in_weight (g y) (fun v => (hg y v).norm) hU) (value_nonneg _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  rw [hLeadDistinct _ hep] at hT
  rw [hLeadDistinct _ fun y => (SignTypeExactsCondition.inl_mem_inr fun v => SignTypeExactsCondition.adjoin_eq_top (I y v)).ep_impl]
  simp only [logHeightLeFinrank] at hT
  simp only [coeff_identity_add_identity, some_eq]
  exact (hA.trans hT).mono (le_of_eq (by ring))

lemma ConstVarSaturationData.sum_small_gt (p : AddMonoidAlgebraData) : ConstVarSaturationData D i p True fun s => adjoinEqTop (s = none) where
  ep_impl _ := (SignTypeExactsCondition.adjoin_eq_top _).ep_impl
  sum := by simp [some_eq]
  small := by rw [some_eq]; simp
  pole := ⟨0, by rw [some_eq]; simp⟩
  div := ⟨0, by rw [some_eq]; simp⟩
  norm _ := (one_bound_add_monoid_algebra_sign_type _).trans (one_le_pow₀ one_le_two)

lemma ConstVarSaturationData.mono {p p' : AddMonoidAlgebraData} {I : Prop} {g : ThreeSymbols → SubmoduleAddMonoidAlgebraFrame} (h : ConstVarSaturationData D i p I g) (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : ConstVarSaturationData D i p' I g where
  ep_impl := h.ep_impl
  sum := h.sum
  small := h.small.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h1))
  pole := dest_zpow_add h.pole (by omega)
  div := dest_zpow_add h.div (by omega)
  norm s := (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)

theorem matrix_le_pow_cut_out_in_weight {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : MatrixAddMonoidAlgebraFrame → Prop) (T : X → Y → SubmoduleAddMonoidAlgebraFrame)
    (hT : IdealMvPowerSeriesAddMonoidAlgebraFrame n T) (he : ∀ x y, CoeffSupportCondition 0 i (T x y)) (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, lengthInProof e ≤ d) :
    ((Matrix.of fun x y => coeffSum P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := hT
  have h := matrix_le_card_box (i := i) (d := d) P T A B hT fun x y e h => ⟨fun j hj => (he x y e h j hj).2, hd x y e h⟩
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := Nat.cast_le.2 h
    _ ≤ _ := by push_cast; gcongr

theorem card_le_rank_cut_out_in_weight {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, CoreCondition (1 / (16 * card X)) (adjoinEqTop (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := card_le_rank A hA hc

namespace IdealMvPowerSeriesAddMonoidAlgebraFrame
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → SubmoduleAddMonoidAlgebraFrame}
lemma mono (h : IdealMvPowerSeriesAddMonoidAlgebraFrame n T) (e : n ≤ n') : IdealMvPowerSeriesAddMonoidAlgebraFrame n' T := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, A, B, hM.trans e, hT⟩
lemma congr (h : IdealMvPowerSeriesAddMonoidAlgebraFrame n T) (e : ∀ x y, T' x y = T x y) : IdealMvPowerSeriesAddMonoidAlgebraFrame n T' := by
  rwa [show T' = T from funext₂ e]
lemma comp (h : IdealMvPowerSeriesAddMonoidAlgebraFrame n T) (f : X' → X) (g : Y' → Y) : IdealMvPowerSeriesAddMonoidAlgebraFrame n fun x y => T (f x) (g y) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, fun m x => A m (f x), fun m y => B m (g y), hM, fun x y => hT _ _⟩
lemma swap (h : IdealMvPowerSeriesAddMonoidAlgebraFrame n T) : IdealMvPowerSeriesAddMonoidAlgebraFrame n fun y x => T x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, B, A, hM, fun y x => (hT x y).trans (sum_congr rfl fun m _ => mul_comm _ _)⟩
lemma left (f : X → SubmoduleAddMonoidAlgebraFrame) : IdealMvPowerSeriesAddMonoidAlgebraFrame 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ => f, fun _ _ => 1, by simp, fun x y => by simp⟩
lemma right (f : Y → SubmoduleAddMonoidAlgebraFrame) : IdealMvPowerSeriesAddMonoidAlgebraFrame 1 fun (_ : X) y => f y := (left f).swap
lemma triv [Fintype X] (T : X → Y → SubmoduleAddMonoidAlgebraFrame) : IdealMvPowerSeriesAddMonoidAlgebraFrame (card X) T :=
  ⟨X, inferInstance, fun m x => adjoinEqTop (m = x), T, le_rfl, fun x y => (sum_identity_bool x fun m => T m y).symm⟩
lemma mul (h : IdealMvPowerSeriesAddMonoidAlgebraFrame n T) (h' : IdealMvPowerSeriesAddMonoidAlgebraFrame n' T') : IdealMvPowerSeriesAddMonoidAlgebraFrame (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  obtain ⟨M', iM', A', B', hM', hT'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hM hM' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hM)
  · beta_reduce
    rw [hT, hT', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => mul_mul_mul_comm ..
lemma algebra_map_iff [Fintype J] {T : J → X → Y → SubmoduleAddMonoidAlgebraFrame} (h : ∀ j, IdealMvPowerSeriesAddMonoidAlgebraFrame n (T j)) :
    IdealMvPowerSeriesAddMonoidAlgebraFrame (card J * n) fun x y => ∑ j, T j x y := by
  choose M iM A B hM hT using h
  refine ⟨Σ j, M j, inferInstance, fun m => A m.1 m.2, fun m => B m.1 m.2, ?_, fun x y => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun j _ => hM j
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => hT j x y
lemma mpr_in_proof [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → SubmoduleAddMonoidAlgebraFrame} (h : IdealMvPowerSeriesAddMonoidAlgebraFrame n T) :
    IdealMvPowerSeriesAddMonoidAlgebraFrame n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  refine ⟨M, iM, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), hM, fun x y => ?_⟩
  simp only [hT, sum_mul_sum]
  calc ∑ a, ∑ b, ∑ m, A m (x, a) * B m (y, b) = ∑ a, ∑ m, ∑ b, A m (x, a) * B m (y, b) :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm
end IdealMvPowerSeriesAddMonoidAlgebraFrame

open W (F)
def CutOutInWeightImpl {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  IdealMvPowerSeriesAddMonoidAlgebraFrame (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace CutOutInWeightImpl
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → SubmoduleAddMonoidAlgebraFrame}
lemma mono (h : CutOutInWeightImpl sd b T) (e : b ≤ b') : CutOutInWeightImpl sd b' T :=
  IdealMvPowerSeriesAddMonoidAlgebraFrame.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : CutOutInWeightImpl sd b T) (e : ∀ x, T' x = T x) : CutOutInWeightImpl sd b T' := by rwa [funext e]
lemma aeval_iff : CutOutInWeightImpl sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, by simp; positivity, fun x y => by simp⟩
lemma intermediate_field_gt {flagCutOutInWeight : Λ' → Bool} (h : CutOutInWeightImpl sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, flagCutOutInWeight j = sd i → x j = y j) → g x i = g y i) : CutOutInWeightImpl flagCutOutInWeight b fun x => T (g x) := by
  refine (IdealMvPowerSeriesAddMonoidAlgebraFrame.comp h g g).congr fun x y => congrArg T (funext fun i => ?_)
  cases hi : sd i
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_false]
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_true]
lemma support_eq_algebra_map {flagCutOutInWeight : Λ' → Bool} (h : CutOutInWeightImpl sd b T) (r : Λ → Λ') (e : ∀ i, flagCutOutInWeight (r i) = sd i) :
    CutOutInWeightImpl flagCutOutInWeight b fun x => T fun i => x (r i) := h.intermediate_field_gt _ fun i _ _ H => H _ (e i)
lemma det_log (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : CutOutInWeightImpl sd 0 T := by
  rw [CutOutInWeightImpl, Real.rpow_zero]
  cases p
  · exact (IdealMvPowerSeriesAddMonoidAlgebraFrame.left T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_false]
  · exact (IdealMvPowerSeriesAddMonoidAlgebraFrame.right T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_true]
lemma mul (h : CutOutInWeightImpl sd b T) (h' : CutOutInWeightImpl sd b' T') : CutOutInWeightImpl sd (b + b') fun x => T x * T' x := by
  rw [CutOutInWeightImpl, Real.rpow_add two_pos]
  exact IdealMvPowerSeriesAddMonoidAlgebraFrame.mul h h'
lemma inl_mem_inr [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ j, CutOutInWeightImpl sd (b j) (T j)) :
    CutOutInWeightImpl sd (∑ j, b j) fun x => ∏ j, T j x := by
  induction (univ : Finset J) using Finset.induction_on with
  | empty => exact det_log true fun _ _ _ => rfl
  | insert j s e i => simpa only [sum_insert e, prod_insert e] using (h j).mul i
lemma mpr_in_proof [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → SubmoduleAddMonoidAlgebraFrame} (p : Λ' → Bool) (h : CutOutInWeightImpl (Sum.elim sd p) b T) :
    CutOutInWeightImpl sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => p j = true) fun _ => F).symm
  have h' := IdealMvPowerSeriesAddMonoidAlgebraFrame.mpr_in_proof (IdealMvPowerSeriesAddMonoidAlgebraFrame.comp h (fun z : (Λ → F) × ({j // ¬ p j = true} → F) => Sum.elim z.1 (e (0, z.2)))
    fun z : (Λ → F) × ({j // p j = true} → F) => Sum.elim z.1 (e (z.2, 0)))
  refine h'.congr fun x y => ?_
  beta_reduce
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext ?_)
  rintro (j | j)
  · cases hj : sd j <;> simp [hj]
  · cases hj : p j <;> simp [hj, e]
lemma cut_out_in_weight_gt (i j : Λ) : CutOutInWeightImpl sd (if sd i = sd j then 0 else 1) fun x => adjoinEqTop (x i = x j) := by
  split_ifs with hij
  · exact det_log (sd i) fun x y e => by rw [e i rfl, e j hij.symm]
  · have h : IdealMvPowerSeriesAddMonoidAlgebraFrame (2 ^ (1 : ℝ)) fun a c : F => (adjoinEqTop (a = c) : SubmoduleAddMonoidAlgebraFrame) := (IdealMvPowerSeriesAddMonoidAlgebraFrame.triv _).mono (by simp)
    cases hi : sd i
    · have hj : sd j = true := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
    · have hj : sd j = false := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).swap.congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
lemma algebra_map_iff [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ j, CutOutInWeightImpl sd b (T j)) :
    CutOutInWeightImpl sd (b + n) fun x => ∑ j, T j x := by
  refine (IdealMvPowerSeriesAddMonoidAlgebraFrame.algebra_map_iff h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
end CutOutInWeightImpl

end
end ArithmeticProofFramework.DyadicCycleBound
