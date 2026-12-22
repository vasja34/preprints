-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.Deduction
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.FibreNofun
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ImpIntermediateField
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ToFunInl
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.Index

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

variable {ι κ κ' : Type} {T : ℕ}

structure AddBoxData where
  ep_impl : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add AddBoxData := ⟨fun p q => ⟨p.ep_impl + q.ep_impl, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def AddBoxData.Le (p q : AddBoxData) : Prop := p.ep_impl ≤ q.ep_impl ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def algebraicIndependentAlgebraic {S : Type} (z : BinaryVector T → ι → F) (a b : BinaryVector T → S → F) : BinaryVector T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (frameInProof : Frame) (h i : ℕ) (p : AddBoxData) [Fintype ι] (f : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (BinaryVector T → ι ⊕ Bool × S → F) → SubmoduleAddMonoidAlgebraFrame), card S ≤ p.S ∧ ArgCondition p.s p.α B ∧
    (∀ x, idealEqLog frameInProof.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ CoeffSupportCondition 0 (i + p.ep_impl) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + frameInProof.s ≤ h →
      SubmoduleSpanConditionNormFlags frameInProof h i p.ep_impl c (fun z (a b : BinaryVector T → S → F) => f z * adjoinEqTop (a = b)) fun z a b => B (algebraicIndependentAlgebraic z a b)

def SubmoduleCardConditionBoxEmpty (s α a : ℕ) (f : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame) (g : (BinaryVector T → κ → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BinaryVector T → ι ⊕ A → F) → SubmoduleAddMonoidAlgebraFrame) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    @ArgCondition Val.aevalEqZeroSValid _ _ s α L ∧ (∀ x, SignTypeExactsCondition (L x)) ∧ (∀ k, CompCondition (r · k)) ∧
    ∀ x, f x = ∑ u : BinaryVector T → A → F, L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def submoduleSparseCompaction {Q J submoduleSubmonoidEnd Kv : Type} [Fintype Q] (x : BinaryVector T → Q × J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∏ g, ∏ q, prImpl fun p => x g (q, p)
def submoduleBoxEmpty {Q J submoduleSubmonoidEnd Kv : Type} [Fintype Q] (x : BinaryVector T → Q × J × (submoduleSubmonoidEnd ⊕ Kv) → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∏ g, ∏ q, deductionImpl fun p => x g (q, p)
def submoduleBoth {J submoduleSubmonoidEnd Kv : Type} (x : BinaryVector T → J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : SubmoduleAddMonoidAlgebraFrame :=
  prImpl (J := BinaryVector T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame) (g : (BinaryVector T → κ → F) → SubmoduleAddMonoidAlgebraFrame) (x : BinaryVector T → ι ⊕ κ → F) : SubmoduleAddMonoidAlgebraFrame :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (frameInProof : Frame) (T h i : ℕ) (p : AddBoxData)
def HFCondition (W N τ v : ℕ) : Prop := ∀ (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card submoduleSubmonoidEnd ≤ τ → card Kv ≤ v → Box frameInProof h i p (submoduleSparseCompaction (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
def CardBoxCondition (W N b : ℕ) : Prop := ∀ (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card submoduleSubmonoidEnd + card Kv ≤ b → Box frameInProof h i p (submoduleBoxEmpty (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
def XB (N τ v : ℕ) : Prop := ∀ (J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
  card J ≤ N → card submoduleSubmonoidEnd ≤ τ → card Kv ≤ v → Box frameInProof h i p (submoduleBoth (T := T) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
end

def FrameFlatCondition (V : Val) (frameInProof : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  frameInProof.Flat i₀ i₁ h ∧ frameInProof.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧ ∃ C₀ C₀' β φ, ValConditionEqualityGadgets (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.SrcCompatAevalIffTgtData j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ frameInProof.D

section
variable {s s' α α' a a' : ℕ} {f : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} {g : (BinaryVector T → κ → F) → SubmoduleAddMonoidAlgebraFrame} {k : (BinaryVector T → κ' → F) → SubmoduleAddMonoidAlgebraFrame}
lemma SubmoduleCardConditionBoxEmpty.mono (H : SubmoduleCardConditionBoxEmpty s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') : SubmoduleCardConditionBoxEmpty s' α' a' f g :=
  let ⟨A, _, L, r, hA, hL, H⟩ := H
  ⟨A, _, L, r, hA.trans h3, @StarCastGtCondition.mono Val.aevalEqZeroSValid _ _ _ _ _ _ _ _ _ hL h1 h2 fun _ _ => rfl, H⟩
lemma SubmoduleCardConditionBoxEmpty.trans (H : SubmoduleCardConditionBoxEmpty s α a f g) (H' : SubmoduleCardConditionBoxEmpty s' α' a' g k) : SubmoduleCardConditionBoxEmpty (s + s') (α + α') (a + a') f k := by
  let := Val.aevalEqZeroSValid
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let ρ : ι ⊕ A → ι ⊕ (A ⊕ A') := Sum.map id .inl
  let φ (x : ι ⊕ (A ⊕ A') → F) : κ ⊕ A' → F := Sum.elim (r (x ∘ ρ)) fun j => x (.inr (.inr j))
  have hφ : ∀ j, CompCondition (φ · j) := by
    rintro (j | j)
    exacts [(hr j).support_eq_algebra_map ρ, .exists_arithmetic_abelian_heights _]
  have hElimIdentityBoxEmpty (x : ι → F) (u : A → F) (u' : A' → F) : Sum.elim x (Sum.elim u u') ∘ ρ = Sum.elim x u := by
    ext (j | j) <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => x g ∘ ρ) * L' fun g => φ (x g), fun x => r' (φ x),
    by rw [Fintype.card_sum]; omega, (hL.support_eq_algebra_map ρ).mul (hL'.comp φ hφ), fun x => (hs _).mul (hs' _),
    fun j => val_gt_to_fun_inl (hr' j) hφ, fun x => ?_⟩
  simp only [e, e', elim_gt_sum_product_formulas, mul_sum, mul_assoc, φ, hElimIdentityBoxEmpty, Sum.elim_inr]
lemma SubmoduleCardConditionBoxEmpty.comp (r : (ι → F) → κ → F) (hr : ∀ j, CompCondition (r · j)) : SubmoduleCardConditionBoxEmpty 0 0 0 (fun x => g fun h => r (x h)) g := by
  let := Val.aevalEqZeroSValid
  refine ⟨Empty, inferInstance, fun _ => 1, fun x => r fun j => x (.inl j), by simp,
    (StarCastGtCondition.det_log one_gt).mono le_rfl le_rfl fun _ _ => prod_const_one, fun _ => .ack_membership, fun j => (hr j).support_eq_algebra_map _, fun x => ?_⟩
  simp
variable [V : Val] [Fintype ι] [Fintype κ] {frameInProof : Frame} {h i i₁ : ℕ} {p q : AddBoxData}
private lemma Box.box_frame_box_empty (H : Box frameInProof h i p f) (e : p.Le q) (he : q.ep_impl = p.ep_impl) : Box frameInProof h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, e3Impl, e4⟩ := e
  have := Nat.mul_le_mul_right (2 ^ T) e1
  rw [Box, he]
  exact ⟨S, _, B, hS.trans e4, hB.mono e2 e3Impl fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two this), (hn x).2⟩, fun c hc => hR c (by omega)⟩
lemma Box.mono (H : Box frameInProof h i p f) (e : p.Le q) (hF : frameInProof.Flat i (i + q.ep_impl) h) : Box frameInProof h i q f := by
  refine Box.box_frame_box_empty (p := { p with ep_impl := q.ep_impl }) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.1
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by simp only; omega)⟩, fun c hc => ?_⟩
  simp only [hk]
  exact (hR c hc).trans (.sum_small_gt (hF.intermediate_field_gt (by omega) (by omega) (by omega)) fun _ _ _ => (hn _).2)
lemma Box.congr {f'} (H : Box frameInProof h i p f) (e : ∀ x, f' x = f x) : Box frameInProof h i p f' := by rwa [funext e]
lemma Box.subring_linear_map (H : @ArgCondition Val.aevalEqZeroSValid _ _ s α f) (hf : ∀ x, SignTypeExactsCondition (f x)) : Box frameInProof h i ⟨0, 0, s, α, 0⟩ f :=
  ⟨Empty, inferInstance, fun x => f fun g j => x g (.inl j), by simp, (StarCastGtCondition.lift_val H).support_eq_algebra_map _,
    fun x => ⟨by simpa using (hf _).filter_le_b, (hf _).ep_impl⟩, fun c _ =>
      (SubmoduleSpanConditionNormFlags.refl_impl _).congr (fun _ _ _ => rfl) fun z a b => by simp [algebraicIndependentAlgebraic, Subsingleton.elim a b]⟩

section
variable {S S' : Type}
private def inlBoxEmpty : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma inl_identity_box_empty (z : BinaryVector T → ι → F) (a b : BinaryVector T → S ⊕ S' → F) (g : BinaryVector T) :
    algebraicIndependentAlgebraic z a b g ∘ inlBoxEmpty = algebraicIndependentAlgebraic z (toFunInlSumProductFormulas _ S S' a).1 (toFunInlSumProductFormulas _ S S' b).1 g := by
  ext (j | ⟨_ | _, s⟩) <;> rfl
omit V in
private lemma elim_identity_box_empty (w : BinaryVector T → κ → F) (z : BinaryVector T → ι → F) (a b : BinaryVector T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => algebraicIndependentAlgebraic z a b g (.inr (p.1, .inr p.2))) =
      algebraicIndependentAlgebraic w (toFunInlSumProductFormulas _ S S' a).2 (toFunInlSumProductFormulas _ S S' b).2 := by
  ext g (j | ⟨_ | _, s⟩) <;> rfl
end

lemma Box.primes_enn_real_le_x {S A : Type} [Fintype S] [Fintype A] {e m : ℕ} (L : (BinaryVector T → (ι ⊕ Bool × S) ⊕ A → F) → SubmoduleAddMonoidAlgebraFrame)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, CompCondition (r · j)) (hL : ArgCondition s α L)
    (hn : ∀ x, idealEqLog frameInProof.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ CoeffSupportCondition 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + frameInProof.s ≤ h → SubmoduleSpanConditionNormFlags frameInProof h i e c (fun z (a b : BinaryVector T → S → F) => f z * adjoinEqTop (a = b))
      fun z a b => ∑ u : BinaryVector T → A → F, L (fun g => Sum.elim (algebraicIndependentAlgebraic z a b g) (u g)) *
        g fun h => r (Sum.elim (algebraicIndependentAlgebraic z a b h) (u h))) (H' : Box frameInProof h (i + e) p g) :
    Box frameInProof h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS, hB, hNatDegreeLeNValFrameCellsData, hR⟩ := H'
  let ρ : (ι ⊕ Bool × S) ⊕ A → (ι ⊕ Bool × (S ⊕ S')) ⊕ A := Sum.map inlBoxEmpty id
  let φ (x : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F) : κ ⊕ Bool × S' → F :=
    Sum.elim (r (x ∘ ρ)) fun p => x (.inl (.inr (p.1, .inr p.2)))
  have hφ : ∀ j, CompCondition (φ · j) := by
    rintro (j | j)
    exacts [(hr j).support_eq_algebra_map ρ, .exists_arithmetic_abelian_heights _]
  have hElimIdentityBoxEmpty (x : ι ⊕ Bool × (S ⊕ S') → F) (u : A → F) : Sum.elim x u ∘ ρ = Sum.elim (x ∘ inlBoxEmpty) u := by
    ext (j | j) <;> rfl
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : BinaryVector T → A → F,
    L (fun g => Sum.elim (x g) (u g) ∘ ρ) * B fun g => φ (Sum.elim (x g) (u g)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hS _
  · refine ((hL.support_eq_algebra_map ρ).mul (hB.comp φ hφ)).mpr_in_proof.mono (le_of_eq ?_) le_rfl fun _ _ => rfl
    change _ = s + card A + p.s
    omega
  · refine (sum_bound_sum_product_formulas _ _).trans ((sum_le_card_to_fun_inl (m := m + p.cm) fun u => ?_).trans (le_of_eq ?_))
    · rw [add_mul]
      exact mul_le_pow_index (hn _).1 (hNatDegreeLeNValFrameCellsData _).1
    · rw [add_right_comm]
      rfl
  · change CoeffSupportCondition 0 (i + (e + p.ep_impl)) _
    rw [← add_assoc]
    exact CoeffSupportCondition.mpr_in_proof fun u _ => ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hNatDegreeLeNValFrameCellsData _).2
  change c + (m + card A + p.cm) * 2 ^ T + frameInProof.s ≤ h at hc
  rw [add_mul] at hc
  have first := ((H c (by rw [add_mul] at hc; omega)).mv_polynomial_identity_sign_type_acc (BinaryVector T → S' → F)).frame_gt (toFunInlSumProductFormulas _ S S')
  have second := ((hR (c + (m + card A) * 2 ^ T) (by omega)).comap_algebra_map
    (fun z (a b : BinaryVector T → S → F) (u : BinaryVector T → A → F) => L fun g => Sum.elim (algebraicIndependentAlgebraic z a b g) (u g))
    (fun z a b u g => r (Sum.elim (algebraicIndependentAlgebraic z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sum_le_card_to_fun_inl fun _ => (hn _).1).frame_gt (toFunInlSumProductFormulas _ S S')
  refine (first.trans (second.congr (fun z a b => ?_) fun _ _ _ => rfl)).congr (fun z a b => ?_) fun z a b => ?_
  · simp only [sum_mul, mul_assoc]
  · rw [submodule_identity_to_fun_inl, mul_assoc]
  · simp only [φ, hElimIdentityBoxEmpty, inl_identity_box_empty, Sum.elim_inl, elim_identity_box_empty]
lemma Box.use (H : SubmoduleCardConditionBoxEmpty s α a f g) (H' : Box frameInProof h i p g) : Box frameInProof h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  let ρ : ι ⊕ A → (ι ⊕ Bool × Empty) ⊕ A := Sum.map .inl id
  have hElimIdentityBoxEmpty (z : BinaryVector T → ι → F) (a b : BinaryVector T → Empty → F) (g : BinaryVector T) (u : A → F) :
      Sum.elim (algebraicIndependentAlgebraic z a b g) u ∘ ρ = Sum.elim (z g) u := by
    ext (j | j) <;> rfl
  refine (Box.primes_enn_real_le_x (e := 0) (m := 0) (fun x => L fun g => x g ∘ ρ) (fun x => r (x ∘ ρ))
    (fun j => (hr j).support_eq_algebra_map ρ) ((StarCastGtCondition.lift_val hL).support_eq_algebra_map ρ)
    (fun x => ⟨by simpa using (hs _).filter_le_b, (hs _).ep_impl⟩)
    (fun c _ => (SubmoduleSpanConditionNormFlags.refl_impl _).congr (fun _ _ _ => rfl) fun z a b => ?_) H').box_frame_box_empty ?_ (add_comm _ _)
  · simp only [hElimIdentityBoxEmpty, e z, Subsingleton.elim a b, one_identity_convex_hull_perimeters, mul_one]
  · change 0 + p.ep_impl ≤ p.ep_impl + 0 ∧ 0 + card A + p.cm ≤ p.cm + a ∧ s + card A + p.s ≤ p.s + (s + a) ∧
      α + p.α ≤ p.α + α ∧ card Empty + p.S ≤ p.S + 0
    rw [Fintype.card_empty]
    omega
lemma Box.both (H : Box frameInProof h i p f) (H' : Box frameInProof h (i + p.ep_impl) q g) (hf : ∀ x, SignTypeExactsCondition (f x)) (hg : ∀ x, SignTypeExactsCondition (g x))
    (hF : frameInProof.Flat i (i + (p.ep_impl + q.ep_impl)) h) : Box frameInProof h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  let ρ : ι ⊕ Bool × S → ((ι ⊕ κ) ⊕ Bool × S) ⊕ Empty := fun j => .inl (j.map .inl id)
  have hElimIdentityBoxEmpty (z : BinaryVector T → ι ⊕ κ → F) (a b : BinaryVector T → S → F) (u : BinaryVector T → Empty → F) :
      (fun g j => Sum.elim (algebraicIndependentAlgebraic z a b g) (u g) (ρ j)) = algebraicIndependentAlgebraic (fun g j => z g (.inl j)) a b := by
    ext g (j | j) <;> rfl
  refine (Box.primes_enn_real_le_x (A := Empty) (fun x => B fun g j => x g (ρ j)) (fun x j => x (.inl (.inl (.inr j))))
    (fun j => .exists_arithmetic_abelian_heights _) (hB.support_eq_algebra_map ρ) (fun x => hn _) (fun c hc => ((hR c hc).icc_bound (fun z g j => z g (.inl j))
      fun z => hg fun g j => z g (.inr j)).congr (fun z a b => ?_) fun z a b => ?_) H').box_frame_box_empty ?_ rfl
  · exact mul_right_comm _ _ _
  · simp only [hElimIdentityBoxEmpty, Fintype.sum_unique]
    rfl
  · change p.ep_impl + q.ep_impl ≤ p.ep_impl + q.ep_impl ∧ p.cm + card Empty + q.cm ≤ p.cm + q.cm ∧
      p.s + card Empty + q.s ≤ p.s + q.s ∧ p.α + q.α ≤ p.α + q.α ∧ card S + q.S ≤ p.S + q.S
    rw [Fintype.card_empty]
    omega
lemma Box.mv_polynomial_identity_sign_type_acc (H : Box frameInProof h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (BinaryVector T → ι ⊕ Bool × S → F) → SubmoduleAddMonoidAlgebraFrame, ArgCondition (p.s + card S) p.α B ∧
    (∀ x, idealEqLog frameInProof.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ CoeffSupportCondition 0 (i + p.ep_impl) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + frameInProof.s ≤ h →
      SubmoduleSpanConditionNormFlags frameInProof h i p.ep_impl c (fun z (a b : BinaryVector T → S → F) => f z * adjoinEqTop (a = b)) fun z a b => B (algebraicIndependentAlgebraic z a b) := by
  obtain ⟨S₀, _, B, hCardIdentityRestrict, hB, hn, hR⟩ := H
  obtain ⟨emb⟩ : Nonempty (S₀ ↪ S) := Function.Embedding.nonempty_of_card_le (hCardIdentityRestrict.trans hS)
  let R := {s // s ∉ Set.range emb}
  let e : S₀ ⊕ R ≃ S := (Equiv.sumCongr emb.toEquivRange (.refl R)).trans (.sumCompl _)
  let ρ : ι ⊕ Bool × S₀ → ι ⊕ Bool × S := Sum.map id (Prod.map id fun s => e (.inl s))
  let E : (BinaryVector T → S → F) ≃ (BinaryVector T → S₀ → F) × (BinaryVector T → R → F) :=
    (Equiv.piCongrRight fun _ => e.symm.arrowCongr (.refl F)).trans (toFunInlSumProductFormulas _ S₀ R)
  have hElimIdentityBoxEmpty (z : BinaryVector T → ι → F) (a b : BinaryVector T → S → F) :
      (fun g j => algebraicIndependentAlgebraic z a b g (ρ j)) = algebraicIndependentAlgebraic z (E a).1 (E b).1 := by
    ext g (j | ⟨_ | _, s⟩) <;> rfl
  refine ⟨fun x => B (fun g j => x g (ρ j)) * adjoinEqTop ((fun g (s : R) => x g (.inr (false, e (.inr s)))) =
    fun g s => x g (.inr (true, e (.inr s)))), ?_, fun x => ⟨?_, (hn _).2.mul (SignTypeExactsCondition.adjoin_eq_top _).ep_impl⟩, fun c hc => ?_⟩
  · exact ((hB.support_eq_algebra_map ρ).mul (card_in_proof_to_fun_inl _ _)).mono (Nat.add_le_add_left (Fintype.card_subtype_le _) _) le_rfl
      fun _ _ => rfl
  · exact mul_le_pow_index (m := 0) (hn _).1 (by simpa using one_bound_add_monoid_algebra_sign_type _)
  · refine (((hR c hc).mv_polynomial_identity_sign_type_acc (BinaryVector T → R → F)).frame_gt E).congr (fun z a b => ?_) fun z a b => ?_
    · rw [mul_assoc, mul_identity_tactic_sign_type, ← Prod.ext_iff, E.apply_eq_iff_eq]
    · simp only [hElimIdentityBoxEmpty]
      rfl
end

end
end ArithmeticProofFramework.DyadicCycleBound
