-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CutOutInWeight
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.RecursiveSubmodules
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.InlEqSum

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (frameInProof : Frame) (h i : ℕ) : ℝ := 2 * (2 * (frameInProof.D * h) + 1) ^ i

section
variable {Z T hExpIdentityIdentity EquivPermConditionNormFlags : Type} [Fintype Z] [Fintype T]
structure EncArrTopEncData (D i c : ℕ) (n : ℝ) (L : hExpIdentityIdentity → EquivPermConditionNormFlags → Z → T → T → SubmoduleAddMonoidAlgebraFrame) : Prop where
  ep_impl : ∀ xl ofRealMulVec z tendstoGtCoeff tr, CoeffSupportCondition 0 i (L xl ofRealMulVec z tendstoGtCoeff tr)
  norm : ∀ xl ofRealMulVec, ∑ z, ∑ tendstoGtCoeff, ∑ tr, idealEqLog D (L xl ofRealMulVec z tendstoGtCoeff tr) ≤ 2 ^ c
  left : IdealMvPowerSeriesAddMonoidAlgebraFrame n fun (p : hExpIdentityIdentity × T) (q : EquivPermConditionNormFlags × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : IdealMvPowerSeriesAddMonoidAlgebraFrame n fun (p : hExpIdentityIdentity × Z × T) (q : EquivPermConditionNormFlags × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def submoduleHExpIdentityIdentity (L : hExpIdentityIdentity → EquivPermConditionNormFlags → Z → T → T → SubmoduleAddMonoidAlgebraFrame) (Φ : Z → T → T → SubmoduleAddMonoidAlgebraFrame) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermConditionNormFlags) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ z, ∑ tendstoGtCoeff, ∑ tr, L xl ofRealMulVec z tendstoGtCoeff tr * Φ z tendstoGtCoeff tr
end

def CondSuccCondition {hExpIdentityIdentity EquivPermConditionNormFlags : Type} [Fintype EquivPermConditionNormFlags] (s h k : ℕ) (r : ℝ) (A B : hExpIdentityIdentity → EquivPermConditionNormFlags → ℚ) : Prop :=
  ∃ TrdegOverCondition : Matrix hExpIdentityIdentity EquivPermConditionNormFlags ℚ, (TrdegOverCondition.rank : ℝ) ≤ r ∧ (∀ x y, |TrdegOverCondition x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, CoreCondition (2 * k / 2 ^ s) (A x y) (B x y + TrdegOverCondition x y)

namespace CondSuccCondition
variable {hExpIdentityIdentity EquivPermConditionNormFlags : Type} [Fintype EquivPermConditionNormFlags] {s h k k' : ℕ} {r r' : ℝ} {A B C : hExpIdentityIdentity → EquivPermConditionNormFlags → ℚ}
lemma mono (H : CondSuccCondition s h k r A B) (e : r ≤ r') : CondSuccCondition s h k r' A B := H.imp fun _ a => ⟨a.1.trans e, a.2⟩
lemma matrix_zero_apply (hr : 0 ≤ r) (H : ∀ x y, CoreCondition (2 * k / 2 ^ s) (A x y) (B x y)) : CondSuccCondition s h k r A B :=
  ⟨0, by simpa using hr, fun x y => by simp only [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma of_eq_impl (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : CondSuccCondition s h k r A B :=
  matrix_zero_apply hr fun x y => H x y ▸ CoreCondition.refl_impl (by positivity) _
lemma congr {A' B' : hExpIdentityIdentity → EquivPermConditionNormFlags → ℚ} (H : CondSuccCondition s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B' x y = B x y) :
    CondSuccCondition s h k r A' B' := by
  rwa [show A' = A from funext₂ e, show B' = B from funext₂ e']
lemma trans (H : CondSuccCondition s h k r A B) (H' : CondSuccCondition s h k' r' B C) : CondSuccCondition s h (k + k') (r + r') A C := by
  obtain ⟨M, r1, a1, c1⟩ := H
  obtain ⟨M', r2, a2, c2⟩ := H'
  refine ⟨M' + M, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((M' + M).rank : ℝ) ≤ M'.rank + M.rank := by exact_mod_cast rank_bound_index M' M
    linarith
  · have := abs_add_le (M' x y) (M x y)
    rw [Matrix.add_apply, Nat.cast_add, add_mul]
    linarith [a1 x y, a2 x y]
  · rw [Matrix.add_apply, ← add_assoc]
    refine ((c1 x y).trans ((c2 x y).elim_sum_sum_type _)).mono (le_of_eq ?_)
    push_cast
    ring
end CondSuccCondition

lemma Frame.frame_nonneg (frameInProof : Frame) (h i : ℕ) : 0 ≤ frameInProof.ρ h i := by
  unfold Frame.ρ
  positivity
lemma Frame.frame_bound (frameInProof : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : frameInProof.ρ h i ≤ frameInProof.ρ h j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) e) zero_le_two

section
variable {Z T hExpIdentityIdentity EquivPermConditionNormFlags : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : hExpIdentityIdentity → EquivPermConditionNormFlags → Z → T → T → SubmoduleAddMonoidAlgebraFrame}
  {Φ : Z → T → T → SubmoduleAddMonoidAlgebraFrame}
lemma EncArrTopEncData.mono (H : EncArrTopEncData D i c n L) (e : i ≤ i') (e' : c ≤ c') : EncArrTopEncData D i' c' n L :=
  ⟨fun xl ofRealMulVec z a b => (H.ep_impl xl ofRealMulVec z a b).mono le_rfl e,
    fun xl ofRealMulVec => (H.norm xl ofRealMulVec).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma EncArrTopEncData.value_nonneg_labelled_tensor (H : EncArrTopEncData D i c n L) : 0 ≤ n := H.left.value_nonneg_labelled_tensor
private lemma EncArrTopEncData.finrank_nonneg (H : EncArrTopEncData D i c n L) (frameInProof : Frame) (h j k : ℕ) :
    0 ≤ k * frameInProof.ρ h j * n * card T / 2 ^ frameInProof.Δ := by
  have := H.value_nonneg_labelled_tensor
  have := frameInProof.frame_nonneg h j
  positivity
lemma EncArrTopEncData.submodule_in_proof_enc_arr_top_enc_data (H : EncArrTopEncData D i c n L) (e : i ≤ i') (he : ∀ z a b, CoeffSupportCondition 0 i' (Φ z a b)) (xl ofRealMulVec) :
    CoeffSupportCondition 0 i' (submoduleHExpIdentityIdentity L Φ xl ofRealMulVec) :=
  CoeffSupportCondition.mpr_in_proof fun z _ => CoeffSupportCondition.mpr_in_proof fun a _ => CoeffSupportCondition.mpr_in_proof fun b _ => ((H.ep_impl xl ofRealMulVec z a b).mono le_rfl e).mul (he z a b)
private lemma submodule_eq_sum_private (xl ofRealMulVec) : submoduleHExpIdentityIdentity L Φ xl ofRealMulVec = ∑ q : Z × T × T, L xl ofRealMulVec q.1 q.2.1 q.2.2 * Φ q.1 q.2.1 q.2.2 := by
  simp only [submoduleHExpIdentityIdentity, Fintype.sum_prod_type]
private lemma EncArrTopEncData.norm' (H : EncArrTopEncData D i c n L) (xl ofRealMulVec) : ∑ q : Z × T × T, idealEqLog D (L xl ofRealMulVec q.1 q.2.1 q.2.2) ≤ 2 ^ c := by
  simpa only [Fintype.sum_prod_type] using H.norm xl ofRealMulVec
lemma EncArrTopEncData.submodule_le_pow_norm_flags (H : EncArrTopEncData D i c n L) (hn : ∀ z a b, idealEqLog D (Φ z a b) ≤ 2 ^ m) (xl ofRealMulVec) :
    idealEqLog D (submoduleHExpIdentityIdentity L Φ xl ofRealMulVec) ≤ 2 ^ (c + m) := by
  rw [submodule_eq_sum_private]
  refine (sum_bound_sum_product_formulas _ _).trans ?_
  simpa using sum_le_pow_sum_product_formulas (M := fun q (_ : Unit) => Φ q.1 q.2.1 q.2.2) (H.norm' xl ofRealMulVec) fun q => by
    simpa using hn _ _ _
private lemma submodule_eq_sum_sum_product_formulas {Y : Type} [Fintype Y] (M G : Z → T → T → Y → SubmoduleAddMonoidAlgebraFrame) (xl ofRealMulVec) :
    submoduleHExpIdentityIdentity L (fun z a b => ∑ y, M z a b y * G z a b y) xl ofRealMulVec = ∑ q : (Z × T × T) × Y,
      L xl ofRealMulVec q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  simp only [submoduleHExpIdentityIdentity, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma EncArrTopEncData.norm_identity_norm_flags {Y : Type} [Fintype Y] (H : EncArrTopEncData D i c n L) {M : Z → T → T → Y → SubmoduleAddMonoidAlgebraFrame}
    (hn : ∀ z a b, ∑ y, idealEqLog D (M z a b y) ≤ 2 ^ m) (xl ofRealMulVec) : ∑ q : (Z × T × T) × Y,
      idealEqLog D (L xl ofRealMulVec q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact sum_le_pow_sum_product_formulas (L := fun q : Z × T × T => L xl ofRealMulVec q.1 q.2.1 q.2.2)
    (M := fun q y => M q.1 q.2.1 q.2.2 y) (H.norm' xl ofRealMulVec) fun q => hn q.1 q.2.1 q.2.2
private lemma EncArrTopEncData.submodule_in_proof_private {n' : ℝ} (H : EncArrTopEncData D i c n L) (hl : IdealMvPowerSeriesAddMonoidAlgebraFrame n' fun a (q : Z × T) => Φ q.1 a q.2) :
    IdealMvPowerSeriesAddMonoidAlgebraFrame (n * n') (submoduleHExpIdentityIdentity L Φ) :=
  (H.left.mul (hl.comp Prod.snd Prod.snd)).mpr_in_proof.congr fun xl ofRealMulVec => by
    simp only [submoduleHExpIdentityIdentity, Fintype.sum_prod_type]
    exact sum_comm
private lemma EncArrTopEncData.submodule_in_proof_norm_flags {n' : ℝ} (H : EncArrTopEncData D i c n L) (hr : IdealMvPowerSeriesAddMonoidAlgebraFrame n' fun (q : Z × T) b => Φ q.1 q.2 b) :
    IdealMvPowerSeriesAddMonoidAlgebraFrame (n * n') (submoduleHExpIdentityIdentity L Φ) :=
  (H.right.mul (hr.comp Prod.snd Prod.snd)).mpr_in_proof.congr fun xl ofRealMulVec => by simp only [submoduleHExpIdentityIdentity, Fintype.sum_prod_type]
private lemma EncArrTopEncData.matrix_le_pow_norm_flags [Fintype hExpIdentityIdentity] [Fintype EquivPermConditionNormFlags] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : EncArrTopEncData D i c n L) (hD : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, CoeffSupportCondition 0 i (Φ z a b)) (hn : ∀ z a b, idealEqLog D (Φ z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hw : IdealMvPowerSeriesAddMonoidAlgebraFrame n' (submoduleHExpIdentityIdentity L Φ)) :
    ((Matrix.of fun x y => comapBoundZeroLeOneLe H i (submoduleHExpIdentityIdentity L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |comapBoundZeroLeOneLe H i (submoduleHExpIdentityIdentity L Φ x y)| ≤ 2 ^ h := by
  have hn' x y : idealEqLog D (submoduleHExpIdentityIdentity L Φ x y) ≤ 2 ^ h := (hL.submodule_le_pow_norm_flags hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => ?_⟩
  · simpa only [Nat.cast_mul, comapBoundZeroLeOneLe] using
      matrix_le_pow_cut_out_in_weight (d := D * h) (RangeSubmoduleCondition H i) _ hw (hL.submodule_in_proof_enc_arr_top_enc_data le_rfl he) fun x y e => fin_bound hD (hn' x y)
  · exact_mod_cast (sub_pos_coeff_sum_le (H := H) hi (hL.submodule_in_proof_enc_arr_top_enc_data le_rfl he x y)).trans (hn' x y)
end

section
variable {Z Z' T T' A hExpIdentityIdentity EquivPermConditionNormFlags : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D i c m : ℕ}
  {n : ℝ} {L : hExpIdentityIdentity → EquivPermConditionNormFlags → Z' → T' × T → T' × T → SubmoduleAddMonoidAlgebraFrame} {M : Z' → T' → T' → A → SubmoduleAddMonoidAlgebraFrame}
private def submoduleNormFlags (L : hExpIdentityIdentity → EquivPermConditionNormFlags → Z' → T' × T → T' × T → SubmoduleAddMonoidAlgebraFrame) (M : Z' → T' → T' → A → SubmoduleAddMonoidAlgebraFrame)
    (r : Z' → T' → T' → A → Z) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermConditionNormFlags) (z : Z) (a b : T) : SubmoduleAddMonoidAlgebraFrame :=
  submoduleIndex (fun q : (Z' × T' × T') × A => L xl ofRealMulVec q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma submodule_identity_norm_flags (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → SubmoduleAddMonoidAlgebraFrame) (xl ofRealMulVec) :
    submoduleHExpIdentityIdentity L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl ofRealMulVec = submoduleHExpIdentityIdentity (submoduleNormFlags L M r) Φ xl ofRealMulVec := by
  rw [submodule_eq_sum_sum_product_formulas, sum_identity_index, submoduleHExpIdentityIdentity]
  refine Eq.symm ((sum_identity_sum_product_formulas _).trans ?_)
  simp only [submoduleNormFlags, submodule_eq_sum]

private lemma EncArrTopEncData.comap_algebra_map (H : EncArrTopEncData D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, CoeffSupportCondition 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, idealEqLog D (M z a b y) ≤ 2 ^ m) : EncArrTopEncData D i (c + m) (card T' * n) (submoduleNormFlags L M r) where
  ep_impl xl ofRealMulVec z a b := submodule_in_proof_index (fun _ => (H.ep_impl _ _ _ _ _).mul (he _ _ _ _)) _ _
  norm xl ofRealMulVec := by
    have := H.norm_identity_norm_flags (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl ofRealMulVec
    rw [sum_identity_index] at this
    rw [sum_identity_sum_product_formulas]
    exact (sum_le_sum fun a _ => sum_le_sum fun b _ => submodule_le_sum_index _ _).trans this
  left := (IdealMvPowerSeriesAddMonoidAlgebraFrame.algebra_map_iff fun a' : T' => IdealMvPowerSeriesAddMonoidAlgebraFrame.x_eq_inr (Y' := Z' × T' × A)
      ((H.left.comp (fun p => (p.1, a', p.2)) fun q => (q.1.1, q.2.1, q.2.2.1, q.1.2.2)).z_x_condition fun q =>
        M q.2.1 a' q.2.2.1 q.2.2.2 * adjoinEqTop (q.1.2.1 = r q.2.1 a' q.2.2.1 q.2.2.2))).congr fun p q => by
    simp only [submoduleNormFlags, submoduleIndex, Fintype.sum_prod_type, mul_comm (adjoinEqTop _), mul_assoc]
    exact sum_comm
  right := (IdealMvPowerSeriesAddMonoidAlgebraFrame.algebra_map_iff fun b' : T' => IdealMvPowerSeriesAddMonoidAlgebraFrame.x_eq_inr (Y' := Z' × T' × A)
      ((H.right.swap.comp (fun q => (q.1, b', q.2)) fun p => (p.1.1, p.2.1, p.2.2.1, p.1.2.2)).z_x_condition fun p =>
        M p.2.1 p.2.2.1 b' p.2.2.2 * adjoinEqTop (p.1.2.1 = r p.2.1 p.2.2.1 b' p.2.2.2))).swap.congr fun p q => by
    simp only [submoduleNormFlags, submoduleIndex, Fintype.sum_prod_type, mul_comm (adjoinEqTop _), mul_assoc]
    exact (sum_identity_sum_product_formulas _).symm
end

def SubmoduleSpanConditionNormFlags (frameInProof : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∀ (hExpIdentityIdentity EquivPermConditionNormFlags : Type) [Fintype hExpIdentityIdentity] [Fintype EquivPermConditionNormFlags] (n : ℝ) (L : hExpIdentityIdentity → EquivPermConditionNormFlags → Z → T → T → SubmoduleAddMonoidAlgebraFrame), EncArrTopEncData frameInProof.D i c n L →
    CondSuccCondition frameInProof.s h k (k * frameInProof.ρ h (i + k) * n * card T / 2 ^ frameInProof.Δ)
      (fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (submoduleHExpIdentityIdentity L Φ xl ofRealMulVec)) fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + k) (submoduleHExpIdentityIdentity L Φ' xl ofRealMulVec)

namespace SubmoduleSpanConditionNormFlags
variable {frameInProof : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T']
  {Φ Φ' hGtNormFlags : Z → T → T → SubmoduleAddMonoidAlgebraFrame}
lemma refl_impl (Φ : Z → T → T → SubmoduleAddMonoidAlgebraFrame) : SubmoduleSpanConditionNormFlags frameInProof h i 0 c Φ Φ :=
  fun _ _ _ _ _ _ hL => .of_eq_impl (hL.finrank_nonneg ..) fun _ _ => rfl
lemma mono (H : SubmoduleSpanConditionNormFlags frameInProof h i k c Φ Φ') (e : c' ≤ c) : SubmoduleSpanConditionNormFlags frameInProof h i k c' Φ Φ' :=
  fun _ _ _ _ n L hL => H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ toAffinePointGaussianRealDistConditionMono} (H : SubmoduleSpanConditionNormFlags frameInProof h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, toAffinePointGaussianRealDistConditionMono z a b = Φ' z a b) :
    SubmoduleSpanConditionNormFlags frameInProof h i k c Ψ toAffinePointGaussianRealDistConditionMono := by
  rwa [show Ψ = Φ from funext₃ e, show toAffinePointGaussianRealDistConditionMono = Φ' from funext₃ e']
lemma trans (H : SubmoduleSpanConditionNormFlags frameInProof h i k c Φ Φ') (H' : SubmoduleSpanConditionNormFlags frameInProof h (i + k) k' c Φ' hGtNormFlags) : SubmoduleSpanConditionNormFlags frameInProof h i (k + k') c Φ hGtNormFlags := by
  intro hExpIdentityIdentity EquivPermConditionNormFlags _ _ n L hL
  rw [← add_assoc]
  refine ((H _ _ n L hL).trans (H' _ _ n L (hL.mono (Nat.le_add_right ..) le_rfl))).mono ?_
  have := hL.value_nonneg_labelled_tensor
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
  exact frameInProof.frame_bound h (Nat.le_add_right ..)
lemma sum_small_gt {h'} (hF : frameInProof.Flat i (i + k) h') (he : ∀ z a b, CoeffSupportCondition 0 i (Φ z a b)) : SubmoduleSpanConditionNormFlags frameInProof h i k c Φ Φ :=
  fun _ _ _ _ _ _ hL => .of_eq_impl (hL.finrank_nonneg ..) fun xl ofRealMulVec => (frame_identity_index hF (hL.submodule_in_proof_enc_arr_top_enc_data le_rfl he xl ofRealMulVec)).symm
lemma aeval_eq_eval {m h'} (hF : frameInProof.Flat i (i + 1) h') (hE : ∀ z a b, MatrixFinsuppCondition i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, CoeffSupportCondition 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, idealEqLog frameInProof.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m + frameInProof.s ≤ h') :
    SubmoduleSpanConditionNormFlags frameInProof h i 1 c Φ Φ' := by
  refine fun _ _ _ _ n L hL => .matrix_zero_apply (hL.finrank_nonneg ..) fun xl ofRealMulVec => ?_
  have e : comapBoundZeroLeOneLe frameInProof.H i (submoduleHExpIdentityIdentity L Φ xl ofRealMulVec) = comapBoundZeroLeOneLe frameInProof.H i (submoduleHExpIdentityIdentity L Φ' xl ofRealMulVec) := by
    have := (MatrixFinsuppCondition.mpr_in_proof (s := univ) fun z _ => MatrixFinsuppCondition.mpr_in_proof (s := univ) fun a _ => MatrixFinsuppCondition.mpr_in_proof (s := univ) fun b _ =>
      (MatrixFinsuppCondition.refl_impl (L xl ofRealMulVec z a b)).mul (hE z a b)).comap_bound_zero_le_one_le (H := frameInProof.H) 1
    simpa only [one_mul, submoduleHExpIdentityIdentity] using this.symm
  rw [e]
  refine (trunc (s := frameInProof.s) (hL.submodule_in_proof_enc_arr_top_enc_data i.le_succ he xl ofRealMulVec) (hL.submodule_le_pow_norm_flags hn xl ofRealMulVec) ?_).mono ?_
  · exact hc.trans (hF.log_pos_index le_rfl i.lt_succ_self).2.2
  · gcongr
    norm_num
lemma power_series_expand {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : AddMonoidAlgebraData} (hF : frameInProof.Flat i (i + 1) h')
    (L : Z → T → T → Y → SubmoduleAddMonoidAlgebraFrame) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → ThreeSymbols → SubmoduleAddMonoidAlgebraFrame)
    (hL : ∀ z a b y, CoeffSupportCondition 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, idealEqLog frameInProof.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, ConstVarSaturationData frameInProof.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + frameInProof.s ≤ h') (hp : p.SignIdentityWittVectorCondition h' u σ) :
    SubmoduleSpanConditionNormFlags frameInProof h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, adjoinEqTop (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → ThreeSymbols, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g z a b y u (st u) := by
  refine fun _ _ _ _ n L' hL' => .matrix_zero_apply (hL'.finrank_nonneg ..) fun xl ofRealMulVec => ?_
  obtain ⟨h1, h2, h3⟩ := hF.log_pos_index le_rfl i.lt_succ_self
  rw [submodule_eq_sum_sum_product_formulas, submodule_eq_sum_sum_product_formulas, Nat.cast_one, mul_one]
  exact sum_congr_le_rfl_map _ (fun q : (Z × T × T) × Y => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2)
    h1 h2 h3 (fun q => (hL'.ep_impl _ _ _ _ _).mul (hL _ _ _ _)) (hL'.norm_identity_norm_flags hn xl ofRealMulVec) (fun q u => hg ..) hU hc hp
lemma drop {m : ℕ} {endIsAlgebraicIntermediateField KillKillData : Z → T → T → SubmoduleAddMonoidAlgebraFrame} (hF : frameInProof.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + endIsAlgebraicIntermediateField z a b + KillKillData z a b)
    (he : ∀ z a b, CoeffSupportCondition 0 i (Φ' z a b) ∧ CoeffSupportCondition 0 i (endIsAlgebraicIntermediateField z a b) ∧ CoeffSupportCondition 0 i (KillKillData z a b))
    (hn : ∀ z a b, idealEqLog frameInProof.D (endIsAlgebraicIntermediateField z a b) ≤ 2 ^ m ∧ idealEqLog frameInProof.D (KillKillData z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : IdealMvPowerSeriesAddMonoidAlgebraFrame (card T / 2 ^ frameInProof.Δ) fun a (q : Z × T) => endIsAlgebraicIntermediateField q.1 a q.2)
    (hr : IdealMvPowerSeriesAddMonoidAlgebraFrame (card T / 2 ^ frameInProof.Δ) fun (q : Z × T) b => KillKillData q.1 q.2 b) : SubmoduleSpanConditionNormFlags frameInProof h i 1 c Φ Φ' := by
  intro hExpIdentityIdentity EquivPermConditionNormFlags _ _ n L hL
  obtain ⟨r1, a1⟩ := hL.matrix_le_pow_norm_flags (H := frameInProof.H) frameInProof.valuePosValFrameCellsData hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1) hc
    (hL.submodule_in_proof_private hl)
  obtain ⟨r2, a2⟩ := hL.matrix_le_pow_norm_flags (H := frameInProof.H) frameInProof.valuePosValFrameCellsData hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2) hc
    (hL.submodule_in_proof_norm_flags hr)
  refine ⟨(.of fun x y => comapBoundZeroLeOneLe frameInProof.H i (submoduleHExpIdentityIdentity L endIsAlgebraicIntermediateField x y)) + .of fun x y => comapBoundZeroLeOneLe frameInProof.H i (submoduleHExpIdentityIdentity L KillKillData x y), ?_,
    fun x y => ?_, fun x y => ?_⟩
  · refine (Nat.cast_le.2 (rank_bound_index _ _)).trans ?_
    have := hL.value_nonneg_labelled_tensor
    calc _ ≤ frameInProof.ρ h i * n * card T / 2 ^ frameInProof.Δ := by
          rw [Nat.cast_add, Frame.ρ]
          refine (add_le_add r1 r2).trans (le_of_eq ?_)
          ring
      _ ≤ _ := by
          rw [Nat.cast_one, one_mul]
          gcongr
          exact frameInProof.frame_bound h i.le_succ
  · refine (abs_add_le _ _).trans ((add_le_add (a1 x y) (a2 x y)).trans (le_of_eq ?_))
    push_cast
    ring
  · have split : submoduleHExpIdentityIdentity L Φ x y = submoduleHExpIdentityIdentity L Φ' x y + (submoduleHExpIdentityIdentity L endIsAlgebraicIntermediateField x y + submoduleHExpIdentityIdentity L KillKillData x y) := by
      simp only [submoduleHExpIdentityIdentity, e, mul_add, sum_add_distrib, add_assoc]
    simp only [Matrix.add_apply, Matrix.of_apply]
    rw [frame_identity_index hF (hL.submodule_in_proof_enc_arr_top_enc_data le_rfl (fun z a b => (he z a b).1) x y), split, comapBoundZeroLeOneLe, coeff_sum_identity_add_monoid_algebra_sign_type, coeff_sum_identity_add_monoid_algebra_sign_type]
    exact CoreCondition.refl_impl (by positivity) _
lemma comap_algebra_map {A : Type} [Fintype A] {m : ℕ} (H : SubmoduleSpanConditionNormFlags frameInProof h i k (c + m) Φ Φ') (M : Z' → T' → T' → A → SubmoduleAddMonoidAlgebraFrame)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, CoeffSupportCondition 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, idealEqLog frameInProof.D (M z a b y) ≤ 2 ^ m) :
    SubmoduleSpanConditionNormFlags frameInProof h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro hExpIdentityIdentity EquivPermConditionNormFlags _ _ n L hL
  refine ((H _ _ _ _ (hL.comap_algebra_map r he hn)).congr (fun xl ofRealMulVec => ?_) fun xl ofRealMulVec => ?_).mono (le_of_eq ?_)
  · rw [submodule_identity_norm_flags]
  · rw [submodule_identity_norm_flags]
  · rw [Fintype.card_prod, Nat.cast_mul]
    ring
lemma frame_gt (H : SubmoduleSpanConditionNormFlags frameInProof h i k c Φ Φ') (e : T' ≃ T) :
    SubmoduleSpanConditionNormFlags frameInProof h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro hExpIdentityIdentity EquivPermConditionNormFlags _ _ n L hL
  have hp (Ψ : Z → T → T → SubmoduleAddMonoidAlgebraFrame) xl ofRealMulVec : submoduleHExpIdentityIdentity L (fun z a b => Ψ z (e a) (e b)) xl ofRealMulVec =
      submoduleHExpIdentityIdentity (fun xl ofRealMulVec z a b => L xl ofRealMulVec z (e.symm a) (e.symm b)) Ψ xl ofRealMulVec := by
    simp only [submoduleHExpIdentityIdentity, ← e.sum_comp, e.symm_apply_apply]
  have hL' : EncArrTopEncData frameInProof.D i c n fun xl ofRealMulVec z a b => L xl ofRealMulVec z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.ep_impl _ _ _ _ _, fun xl ofRealMulVec => by
      simpa only [← e.sum_comp, e.symm_apply_apply] using hL.norm xl ofRealMulVec,
    hL.left.comp (fun p : hExpIdentityIdentity × T => (p.1, e.symm p.2)) fun q : EquivPermConditionNormFlags × Z × T => (q.1, q.2.1, e.symm q.2.2),
    hL.right.comp (fun p : hExpIdentityIdentity × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : EquivPermConditionNormFlags × T => (q.1, e.symm q.2)⟩
  rw [Fintype.card_congr e]
  exact (H _ _ n _ hL').congr (fun xl ofRealMulVec => by rw [hp]) fun xl ofRealMulVec => by rw [hp]
end SubmoduleSpanConditionNormFlags

def aevalNeIdeal {Γ subringMvPolynomial O T hExpIdentityIdentity EquivPermConditionNormFlags : Type} [Fintype Γ] [Fintype subringMvPolynomial] {B : ℕ} (e : Fin B → (subringMvPolynomial ≃ O × T))
    (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame) (Lr : Γ → EquivPermConditionNormFlags → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame) (subalgebraMatrix : Fin B → Γ × O × O → T → T → SubmoduleAddMonoidAlgebraFrame) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermConditionNormFlags) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ γ, ∑ sg : Fin (B + 1) → subringMvPolynomial, Ll γ xl (sg 0) * Lr γ ofRealMulVec (sg (.last B)) *
    ∏ c, subalgebraMatrix c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2

section
variable {Γ subringMvPolynomial O T hExpIdentityIdentity EquivPermConditionNormFlags : Type} [Fintype Γ] [Fintype subringMvPolynomial] [Fintype O] [Fintype T]
private def oneLeValuation (e : subringMvPolynomial ≃ O × T) (C : Γ × O × O → T → T → SubmoduleAddMonoidAlgebraFrame) (γ : Γ) (s s' : subringMvPolynomial) : SubmoduleAddMonoidAlgebraFrame :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def submodulePrivate (e : subringMvPolynomial ≃ O × T) (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame) (R : Γ → EquivPermConditionNormFlags → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermConditionNormFlags)
    (z : Γ × O × O) (a b : T) : SubmoduleAddMonoidAlgebraFrame := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 ofRealMulVec (e.symm (z.2.2, b))

private lemma sum_identity_norm_flags {K : Type} [AddCommMonoid K] (e : subringMvPolynomial ≃ O × T) (G : Γ → subringMvPolynomial → subringMvPolynomial → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun γ _ => sum_congr rfl fun o _ => sum_comm

private lemma submodule_eq_sum_norm_flags (e : subringMvPolynomial ≃ O × T) (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame) (R : Γ → EquivPermConditionNormFlags → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame)
    (C : Γ × O × O → T → T → SubmoduleAddMonoidAlgebraFrame) (xl ofRealMulVec) :
    submoduleHExpIdentityIdentity (submodulePrivate e Ll R) C xl ofRealMulVec = ∑ γ, ∑ s', (∑ s, Ll γ xl s * oneLeValuation e C γ s s') * R γ ofRealMulVec s' := by
  simp only [sum_mul]
  rw [sum_congr rfl fun γ _ => sum_comm, ← sum_identity_norm_flags e]
  simp only [submoduleHExpIdentityIdentity, submodulePrivate, oneLeValuation, e.apply_symm_apply, mul_right_comm]

private lemma card_submodule_norm_flags {D i g a b : ℕ} (e : subringMvPolynomial ≃ O × T) {Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame} {R : Γ → EquivPermConditionNormFlags → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame}
    (e1 : ∀ γ x s, CoeffSupportCondition 0 i (Ll γ x s)) (e2 : ∀ γ x s, CoeffSupportCondition 0 i (R γ x s)) (n1 : ∀ γ x s, idealEqLog D (Ll γ x s) ≤ 2 ^ a)
    (n2Impl : ∀ γ x s, idealEqLog D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card subringMvPolynomial ≤ 2 ^ g) :
    EncArrTopEncData D i (g + g + g + (a + b)) (card (Γ × O)) (submodulePrivate e Ll R) where
  ep_impl _ _ _ _ _ := (e1 _ _ _).mul (e2 _ _ _)
  norm xl ofRealMulVec := by
    refine (sum_identity_norm_flags e fun γ s s' => idealEqLog D (Ll γ xl s * R γ ofRealMulVec s')).le.trans ?_
    simp only [← Fintype.sum_prod_type']
    refine sum_le_pow_index ?_ fun q => mul_le_pow_index (n1 _ _ _) (n2Impl _ _ _)
    simp only [Fintype.card_prod, pow_add, ← mul_assoc]
    gcongr
  left := IdealMvPowerSeriesAddMonoidAlgebraFrame.index (fun (j : Γ × O) (p : hExpIdentityIdentity × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
    (fun q : EquivPermConditionNormFlags × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1, q.2.1.2.1)
  right := (IdealMvPowerSeriesAddMonoidAlgebraFrame.index (fun (j : Γ × O) (q : EquivPermConditionNormFlags × T) => R j.1 q.1 (e.symm (j.2, q.2)))
    (fun p : hExpIdentityIdentity × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
    fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _

private lemma frame_gt_norm_flags {frameInProof : Frame} [Fintype hExpIdentityIdentity] [Fintype EquivPermConditionNormFlags] {B h i k c l m g : ℕ} (e : Fin B → (subringMvPolynomial ≃ O × T))
    (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame) (Lr : Γ → EquivPermConditionNormFlags → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame) (subalgebraMatrix submoduleSubalgebraMatrixNormFlags : Fin B → Γ × O × O → T → T → SubmoduleAddMonoidAlgebraFrame)
    (H : ∀ j, SubmoduleSpanConditionNormFlags frameInProof h (i + j.1 * k) k c (subalgebraMatrix j) (submoduleSubalgebraMatrixNormFlags j))
    (e1 : ∀ γ x s, CoeffSupportCondition 0 i (Ll γ x s)) (e2 : ∀ γ x s, CoeffSupportCondition 0 i (Lr γ x s)) (e3Impl : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix j z a b))
    (e4 : ∀ j z a b, CoeffSupportCondition 0 (i + (j.1 + 1) * k) (submoduleSubalgebraMatrixNormFlags j z a b))
    (n1 : ∀ γ x s, idealEqLog frameInProof.D (Ll γ x s) ≤ 2 ^ l) (n2Impl : ∀ γ x s, idealEqLog frameInProof.D (Lr γ x s) ≤ 2 ^ m)
    (toNNRealSubmodule : ∀ j z a b, idealEqLog frameInProof.D (subalgebraMatrix j z a b) ≤ 2 ^ m) (powBoundNormFlags : ∀ j z a b, idealEqLog frameInProof.D (submoduleSubalgebraMatrixNormFlags j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card subringMvPolynomial ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    CondSuccCondition frameInProof.s h (B * k) (B * k * frameInProof.ρ h (i + B * k) * card Γ * card subringMvPolynomial / 2 ^ frameInProof.Δ)
      (fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (∑ γ, ∑ s, Ll γ xl s * submoduleRecursiveSubmodules (fun j => oneLeValuation (e j) (subalgebraMatrix j) γ) (Lr γ ofRealMulVec) s))
      fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * submoduleRecursiveSubmodules (fun j => oneLeValuation (e j) (submoduleSubalgebraMatrixNormFlags j) γ) (Lr γ ofRealMulVec) s) := by
  induction B generalizing i l Ll with
  | zero => exact .of_eq_impl (by simp) fun xl ofRealMulVec => by simp [submoduleRecursiveSubmodules]
  | succ B ih =>
    have first := H 0 _ _ _ _ ((card_submodule_norm_flags (e 0)
      (R := fun γ ofRealMulVec => submoduleRecursiveSubmodules (fun j : Fin B => oneLeValuation (e j.succ) (subalgebraMatrix j.succ) γ) (Lr γ ofRealMulVec)) e1
      (fun γ x s => submodule_matrix_recursive_submodules (fun _ _ _ => e3Impl _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => submodule_le_pow_recursive_submodules hS (fun _ _ _ => toNNRealSubmodule _ _ _ _) (n2Impl γ x) s) hΓ hS).mono (Nat.le_add_right ..)
      (by rw [add_one_mul] at hc; omega))
    have hk : i ≤ i + k := Nat.le_add_right ..
    have sum_mem_submodule_fin_inf := ih (i := i + k) (l := g + (l + m)) (fun j => e j.succ)
      (fun γ xl s' => ∑ s, Ll γ xl s * oneLeValuation (e 0) (submoduleSubalgebraMatrixNormFlags 0) γ s s') (fun j => subalgebraMatrix j.succ) (fun j => submoduleSubalgebraMatrixNormFlags j.succ)
      (fun j => by convert H j.succ using 1; rw [Fin.val_succ]; ring)
      (fun γ x s' => CoeffSupportCondition.mpr_in_proof fun s _ => ((e1 _ _ _).mono le_rfl hk).mul ((e4 0 _ _ _).mono le_rfl (by simp)))
      (fun γ x s => (e2 γ x s).mono le_rfl hk) (fun j z a b => (e3Impl _ z a b).mono le_rfl hk)
      (fun j z a b => (e4 j.succ z a b).mono le_rfl (by rw [Fin.val_succ]; exact le_of_eq (by ring)))
      (fun γ x s' => (sum_bound_sum_product_formulas _ _).trans
        (sum_le_pow_index hS fun s => mul_le_pow_index (n1 _ _ _) (powBoundNormFlags 0 _ _ _)))
      (fun j => toNNRealSubmodule j.succ) (fun j => powBoundNormFlags j.succ) (by rw [add_one_mul] at hc; omega)
    simp only [submodule_eq_sum_norm_flags, Fin.val_zero, zero_mul, add_zero] at first
    simp only [submodule_eq_matrix_recursive_submodules]
    rw [show (B + 1) * k = k + B * k by ring, ← add_assoc]
    refine (first.trans sum_mem_submodule_fin_inf).mono ?_
    rw [Fintype.card_congr (e 0), Fintype.card_prod, Fintype.card_prod]
    have := frameInProof.frame_bound h (Nat.le_add_right (i + k) (B * k))
    calc _ ≤ k * frameInProof.ρ h (i + k + B * k) * (card Γ * card O : ℕ) * card T / 2 ^ frameInProof.Δ + _ := by gcongr
      _ = _ := by
        push_cast
        ring
end

theorem frame_gt_sum_product_formulas {frameInProof : Frame} {Γ subringMvPolynomial O T hExpIdentityIdentity EquivPermConditionNormFlags : Type} [Fintype Γ] [Fintype subringMvPolynomial] [Fintype O] [Fintype T] [Fintype hExpIdentityIdentity]
    [Fintype EquivPermConditionNormFlags] {B h i k c m g : ℕ} (e : Fin B → (subringMvPolynomial ≃ O × T)) (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame) (Lr : Γ → EquivPermConditionNormFlags → subringMvPolynomial → SubmoduleAddMonoidAlgebraFrame)
    (subalgebraMatrix submoduleSubalgebraMatrixNormFlags : Fin B → Γ × O × O → T → T → SubmoduleAddMonoidAlgebraFrame) (H : ∀ j, SubmoduleSpanConditionNormFlags frameInProof h (i + j.1 * k) k c (subalgebraMatrix j) (submoduleSubalgebraMatrixNormFlags j))
    (e1 : ∀ γ x s, CoeffSupportCondition 0 i (Ll γ x s)) (e2 : ∀ γ x s, CoeffSupportCondition 0 i (Lr γ x s)) (e3Impl : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix j z a b))
    (e4 : ∀ j z a b, CoeffSupportCondition 0 (i + (j.1 + 1) * k) (submoduleSubalgebraMatrixNormFlags j z a b))
    (n1 : ∀ γ x s, idealEqLog frameInProof.D (Ll γ x s) ≤ 2 ^ m) (n2Impl : ∀ γ x s, idealEqLog frameInProof.D (Lr γ x s) ≤ 2 ^ m)
    (toNNRealSubmodule : ∀ j z a b, idealEqLog frameInProof.D (subalgebraMatrix j z a b) ≤ 2 ^ m) (powBoundNormFlags : ∀ j z a b, idealEqLog frameInProof.D (submoduleSubalgebraMatrixNormFlags j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card subringMvPolynomial ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    CondSuccCondition frameInProof.s h (B * k) (B * k * frameInProof.ρ h (i + B * k) * card Γ * card subringMvPolynomial / 2 ^ frameInProof.Δ)
      (fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (aevalNeIdeal e Ll Lr subalgebraMatrix xl ofRealMulVec))
      fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + B * k) (aevalNeIdeal e Ll Lr submoduleSubalgebraMatrixNormFlags xl ofRealMulVec) := by
  have hl (C : Fin B → Γ × O × O → T → T → SubmoduleAddMonoidAlgebraFrame) xl ofRealMulVec : aevalNeIdeal e Ll Lr C xl ofRealMulVec =
      ∑ γ, ∑ s, Ll γ xl s * submoduleRecursiveSubmodules (fun j => oneLeValuation (e j) (C j) γ) (Lr γ ofRealMulVec) s :=
    sum_congr rfl fun γ _ => last_eq_submodule (Ll γ xl) (fun j => oneLeValuation (e j) (C j) γ) (Lr γ ofRealMulVec)
  simp only [hl]
  exact frame_gt_norm_flags e Ll Lr subalgebraMatrix submoduleSubalgebraMatrixNormFlags H e1 e2 e3Impl e4 n1 n2Impl toNNRealSubmodule powBoundNormFlags hΓ hS (by rw [add_mul] at hc; omega)

def logLeFinrank {R : Type} [Fintype R] (lab : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | lab r = some j ∧ κ r = 1}

structure FrameFrameNormData where
  frameInProof : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def DepSubmoduleSubgroupEquivDepData (p : FrameFrameNormData) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → SubmoduleAddMonoidAlgebraFrame) (lab : R → Option (ℕ × Bool))
    (V : (R → F) → X → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  (∀ r j, lab r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → SubmoduleAddMonoidAlgebraFrame, (∀ x, CoeffSupportCondition 0 p.i₀ (L x)) →
    ∑ x, idealEqLog p.frameInProof.D (L x) ≤ 2 ^ p.c →
    CoreCondition (2 * k / 2 ^ p.frameInProof.s) (comapBoundZeroLeOneLe p.frameInProof.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (comapBoundZeroLeOneLe p.frameInProof.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace DepSubmoduleSubgroupEquivDepData
variable {p : FrameFrameNormData} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → SubmoduleAddMonoidAlgebraFrame}
  {lab : R → Option (ℕ × Bool)} {V : (R → F) → X → SubmoduleAddMonoidAlgebraFrame}
lemma refl_impl (f : X → SubmoduleAddMonoidAlgebraFrame) : DepSubmoduleSubgroupEquivDepData p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  have e (x : Q → X) : ∑ κ : Q → Empty → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank nofun (κ q) j ≤ p.σ) * ∏ q, f (x q) =
      ∏ q, f (x q) := by
    rw [Fintype.sum_eq_single (fun _ => nofun) fun _ h => absurd (Subsingleton.elim _ _) h, one_identity_equivalence_loc (by simp [logLeFinrank]),
      one_mul]
  simp only [e]
  exact CoreCondition.refl_impl (by simp) _
lemma sum_small_gt (H : DepSubmoduleSubgroupEquivDepData p k f lab V) (hF : p.frameInProof.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, CoeffSupportCondition 0 (p.i₀ + k) (V κ x)) :
    DepSubmoduleSubgroupEquivDepData p (k + 1) f lab V := by
  refine ⟨fun r j e => ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF.log_pos_index (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, add_identity_add_monoid_algebra_sign_type h1 (CoeffSupportCondition.mpr_in_proof fun x _ => ((hL x).mono le_rfl (Nat.le_add_right ..)).mul
    (CoeffSupportCondition.mpr_in_proof fun κ _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (CoeffSupportCondition.inl_mem_inr fun q _ => he _ _))) (h2.trans h3)]
  refine (H.2 Q hQ L hL hn).mono ?_
  gcongr
  omega
private lemma elim_eq_lab {U B : Type} [Fintype U] [Fintype B] (lab : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    logLeFinrank (Sum.elim lab fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      logLeFinrank lab (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 := by
  obtain ⟨a, c⟩ := j
  simp only [logLeFinrank, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_bool]
  congr 1
  by_cases h : a = n
  · cases c <;> simp [h]
  · simp [h, Ne.symm h]
private lemma elim_iff_lab {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, lab r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, logLeFinrank (Sum.elim lab fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤ σ) ↔
      (∀ j, ∑ q, logLeFinrank lab (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have toLexIdentity q c : logLeFinrank lab (fun r => ω q (.inl r)) (n, c) = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have new c : #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} = ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} := by
    simp only [card_filter, Fintype.sum_prod_type]
  simp only [elim_eq_lab, new]
  refine ⟨fun h => ⟨fun j => (sum_le_sum fun q _ => Nat.le_add_right ..).trans (h j), fun c => ?_⟩, fun h j => ?_⟩
  · simpa [toLexIdentity] using h (n, c)
  · obtain ⟨a, c⟩ := j
    by_cases e : a = n
    · simpa [e, toLexIdentity] using h.2 c
    · simpa [e] using h.1 (a, c)
theorem polynomial_identity_planar_tensor_families (H : DepSubmoduleSubgroupEquivDepData p k f lab V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t : AddMonoidAlgebraData}
    (hF : p.frameInProof.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → SubmoduleAddMonoidAlgebraFrame) (I : (R → F) → X → A → U → Prop)
    (g : (R → F) → X → A → U → ThreeSymbols → SubmoduleAddMonoidAlgebraFrame) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → SubmoduleAddMonoidAlgebraFrame)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, adjoinEqTop (I κ x a u))
    (hM : ∀ κ x a, CoeffSupportCondition 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, idealEqLog p.frameInProof.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, ConstVarSaturationData p.frameInProof.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, adjoinEqTop (∀ c, b (.inl c) = adjoinEqTop (s = some c)) * g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.frameInProof.s ≤ p.h) (ht : t.SignIdentityWittVectorCondition p.h (p.Q * u) p.σ) :
    DepSubmoduleSubgroupEquivDepData p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim lab fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω (.inr (u, b)) := by
  refine ⟨?_, fun Q _ hQ L hL hn' => ?_⟩
  · rintro (r | ⟨u, c | b⟩) j e
    · exact ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩
    · obtain rfl := Option.some.inj e
      exact ⟨Nat.le_add_right .., Nat.lt_succ_self _⟩
    · cases e
  obtain ⟨h1, h2, h3⟩ := hF.log_pos_index (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  let N (x : Q → X) (y : (Q → R → F) × (Q → A)) : SubmoduleAddMonoidAlgebraFrame :=
    adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (y.1 q) j ≤ p.σ) * ∏ q, M (y.1 q) (x q) (y.2 q)
  have hN x : ∑ y, idealEqLog p.frameInProof.D (N x y) ≤ 2 ^ (p.Q * m) := by
    refine le_trans (sum_le_sum fun y _ => ?_) (prod_le_pow_index hQ fun q => hn (x q))
    exact mul_le_card.trans ((mul_le_of_le_one_left (value_nonneg _ _) (one_bound_add_monoid_algebra_sign_type _)).trans (prod_bound _ _))
  have sum_bound_add_le_add_left_condition := sum_congr_le_rfl_map (H := p.frameInProof.H) (c := p.c + p.Q * m) (u := p.Q * u)
    (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * N y.1 y.2)
    (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
    (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) h1 h2 h3
    (fun y => ((hL _).mono le_rfl (Nat.le_add_right ..)).mul ((SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (CoeffSupportCondition.inl_mem_inr fun q _ => hM _ _ _)))
    (by rw [Fintype.sum_prod_type]; exact sum_le_pow_sum_product_formulas (L := L) (M := N) hn' hN) (fun y v => hg _ _ _ _)
    (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht
  refine (CoreCondition.trans (H.2 Q hQ L hL hn') ?_).mono (ε := _ + 2 / 2 ^ p.frameInProof.s) (le_of_eq (by push_cast; ring))
  rw [← add_assoc]
  convert sum_bound_add_le_add_left_condition using 2
  · simp only [hV, N, ← sum_identity_cond_false, prod_mul_distrib, Fintype.sum_prod_type, Fintype.prod_prod_type, mul_sum,
      mul_assoc]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have flags (y : (Q → R → F) × (Q → A)) := inl_le_prod p.σ
      (fun v : Q × U => g (y.1 v.1) (x v.1) (y.2 v.1) v.2) (fun v => g' (y.1 v.1) (x v.1) (y.2 v.1) v.2)
      (fun v => hg' _ _ _ _) fun v => hz _ _ _ _
    simp only [flags, elim_iff_lab fun r j e => (H.1 r j e).2]
    refine (inl_eq_sum_sum_product_formulas fun (κ : Q → R → F) (β : Q × U → Bool ⊕ B → F) =>
      adjoinEqTop ((∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ p.σ) ∧ ∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
        ∏ q, ∑ a, M (κ q) (x q) a * ∏ u, g' (κ q) (x q) a u (β (q, u))).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ => ?_
    simp only [N, ← sum_identity_cond_false, prod_mul_distrib, Fintype.prod_prod_type, mul_sum, ← mul_identity_tactic_sign_type]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun β _ => by ring
theorem rw (H : DepSubmoduleSubgroupEquivDepData p k f lab V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → SubmoduleAddMonoidAlgebraFrame) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, CoeffSupportCondition 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, idealEqLog p.frameInProof.D (M z a b y) ≤ 2 ^ m) (hc : c + m ≤ p.c) :
    SubmoduleSpanConditionNormFlags p.frameInProof h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  refine fun _ _ _ _ n L hL => .matrix_zero_apply (hL.finrank_nonneg ..) fun xl ofRealMulVec => ?_
  have := H.2 Q hQ (submoduleIndex (fun q : (Z × T × T) × Y => L xl ofRealMulVec q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (submodule_in_proof_index (fun _ => (hL.ep_impl _ _ _ _ _).mul (he _ _ _ _)) _)
    ((submodule_le_sum_index _ _).trans ((hL.norm_identity_norm_flags hn xl ofRealMulVec).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [submodule_eq_sum, submodule_eq_sum] at this
  rwa [submodule_eq_sum_sum_product_formulas, submodule_eq_sum_sum_product_formulas]
end DepSubmoduleSubgroupEquivDepData

end
end ArithmeticProofFramework.DyadicCycleBound
