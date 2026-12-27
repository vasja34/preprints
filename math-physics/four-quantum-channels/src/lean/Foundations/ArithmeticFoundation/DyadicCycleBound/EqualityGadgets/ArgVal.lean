-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.SideRow
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.NormLeSingle

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)


noncomputable section

variable {l : ℕ} {Λ Λ' : Type}

def submoduleArgVal (V : Val) (φ : @MatrixOverCondition V) (u : @NumberFieldFinrankConditionVal V → SubmoduleIdealMvPowerSeries l) : SubmoduleAddMonoidAlgebraFrame := ∏ p, @MatrixOverCondition.ev V φ fun r => u r p

def RelativeInequalityAtSubmodule (𝓜 : IntermediateFieldBaseSubmoduleSum l) (V : Val) : Prop := ∀ φ : @MatrixOverCondition V, 𝓜.RelativeInequalityAt (@NumberFieldFinrankConditionVal V) (submoduleArgVal V φ)

lemma relative_inequality_at_gt_elim {𝓜 : IntermediateFieldBaseSubmoduleSum l} {f : (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (h : 𝓜.RelativeInequalityAt Λ f) (r : Λ → Option Λ') (t : Λ → BinaryVector l) :
    𝓜.RelativeInequalityAt Λ' fun a => f fun i p => (r i).elim 0 a (p + t i) := by
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨k, fun i => (arg i).bind r, fun i => sh i + (arg i).elim 0 t, fun a => (h _).trans ?_⟩
  congr 1
  funext i p
  dsimp only
  cases arg i with
  | none => rfl
  | some j => simp [add_assoc]

lemma relative_inequality_at_base (𝓜 : IntermediateFieldBaseSubmoduleSum l) (k : 𝓜.intermediateFieldFinInf) : 𝓜.RelativeInequalityAt (𝓜.NumberFieldFinrankConditionVal k) (𝓜.base k) := ⟨k, some, fun _ => 0, fun a => by simp⟩

lemma submodule_in_proof_arg_val (V : Val) (φ : @MatrixOverCondition V) : @SubmoduleBinaryPolynomial V _ l (2 ^ l) (submoduleArgVal V φ) := by
  refine ⟨Empty, BinaryVector l, inferInstance, inferInstance, fun p r => .inl (r, p), fun _ => φ, by simp, by simp,
    fun x => ?_⟩
  simp [submoduleArgVal]

lemma RelativeInequalityAtSubmodule.star_identity {𝓜 : IntermediateFieldBaseSubmoduleSum l} {V : Val} (h : RelativeInequalityAtSubmodule 𝓜 V) (q : F → F → Prop) (i j : Option Λ) :
    𝓜.RelativeInequalityAt Λ fun a => adjoinEqTop (∀ p, q (i.elim 0 a p) (j.elim 0 a p)) := by
  have := relative_inequality_at_gt_elim (h (.inl fun w => if q (w 0) (w 1) then 1 else 0)) (Sum.elim ![i, j, none] fun _ => none) 0
  convert this using 2 with a
  simp only [submoduleArgVal, MatrixOverCondition.ev, ← prod_identity, Sum.elim_inl, Pi.zero_apply, add_zero]
  refine prod_congr rfl fun p _ => ?_
  by_cases e : q (i.elim 0 a p) (j.elim 0 a p) <;> simp [e]

def RelativeInequalityAtConditionArgVal (𝓜 : IntermediateFieldBaseSubmoduleSum l) (D finsuppAntidiagIffDegree i : ℕ) (Λ : Type) (f : (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  (f = 1 ∨ 𝓜.RelativeInequalityAt Λ f) ∧ (∀ a, CoeffSupportCondition 0 i (f a)) ∧ ∀ a, idealEqLog D (f a) ≤ 2 ^ finsuppAntidiagIffDegree

section
variable {𝓜 : IntermediateFieldBaseSubmoduleSum l} {D finsuppAntidiagIffDegree i : ℕ} {V : Val}
lemma RelativeInequalityAtConditionArgVal.support_eq_algebra_map {f : (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (h : RelativeInequalityAtConditionArgVal 𝓜 D finsuppAntidiagIffDegree i Λ f) (r : Λ → Option Λ') :
    RelativeInequalityAtConditionArgVal 𝓜 D finsuppAntidiagIffDegree i Λ' fun a => f fun j => (r j).elim 0 a := by
  refine ⟨h.1.imp (fun e => by rw [e]; rfl) fun h => ?_, fun a => h.2.1 _, fun a => h.2.2 _⟩
  simpa using relative_inequality_at_gt_elim h r 0
lemma RelativeInequalityAtConditionArgVal.icc_bound {f : (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (h : f = 1 ∨ 𝓜.RelativeInequalityAt Λ f) (hs : ∀ a, SignTypeExactsCondition (f a)) : RelativeInequalityAtConditionArgVal 𝓜 D finsuppAntidiagIffDegree i Λ f :=
  ⟨h, fun a => (hs a).ep_impl, fun a => (hs a).filter_le_b.trans (one_le_pow₀ one_le_two)⟩
lemma RelativeInequalityAtConditionArgVal.ack_membership : RelativeInequalityAtConditionArgVal 𝓜 D finsuppAntidiagIffDegree i Λ 1 := .icc_bound (.inl rfl) fun _ => .ack_membership
lemma RelativeInequalityAtConditionArgVal.eq (h : RelativeInequalityAtSubmodule 𝓜 V) (j k : Λ) : RelativeInequalityAtConditionArgVal 𝓜 D finsuppAntidiagIffDegree i Λ fun a => adjoinEqTop (a j = a k) :=
  .icc_bound (.inr (by simpa [funext_iff] using h.star_identity Eq (some j) (some k))) fun _ => .adjoin_eq_top _
lemma RelativeInequalityAtConditionArgVal.coeff_eq_support (h : RelativeInequalityAtSubmodule 𝓜 V) (c : SubmoduleAddMonoidAlgebraFrame) (hc : c = 0 ∨ c = 1) : RelativeInequalityAtConditionArgVal 𝓜 D finsuppAntidiagIffDegree i Λ fun _ => c := by
  rcases hc with rfl | rfl
  · exact .icc_bound (.inr (by simpa using h.star_identity (fun _ _ => False) none none)) fun _ => .aeval_iff
  · exact .ack_membership
lemma RelativeInequalityAtConditionArgVal.mono {i'} {f : (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (e : i ≤ i') (h : RelativeInequalityAtConditionArgVal 𝓜 D finsuppAntidiagIffDegree i Λ f) : RelativeInequalityAtConditionArgVal 𝓜 D finsuppAntidiagIffDegree i' Λ f :=
  ⟨h.1, fun a => (h.2.1 a).mono le_rfl e, h.2.2⟩
lemma RelativeInequalityAtConditionArgVal.card_eq_algebra_map (h : RelativeInequalityAtSubmodule 𝓜 V) (hV : V.SubringLamCondition D 0 i) (hm : 2 * 2 ^ l ≤ finsuppAntidiagIffDegree) (φ : @MatrixOverCondition V) (r : @NumberFieldFinrankConditionVal V → Λ)
    (t : @NumberFieldFinrankConditionVal V → BinaryVector l) : RelativeInequalityAtConditionArgVal 𝓜 D finsuppAntidiagIffDegree i Λ fun a => submoduleArgVal V φ fun j p => a (r j) (p + t j) :=
  ⟨.inr (relative_inequality_at_gt_elim (h φ) (fun j => some (r j)) t),
    fun a => HasSubmoduleBound.ep_impl (submodule_in_proof_arg_val V φ) hV fun q => a (r q.1) (q.2 + t q.1),
    fun a => (HasSubmoduleBound.filter_le_b (submodule_in_proof_arg_val V φ) hV fun q => a (r q.1) (q.2 + t q.1)).trans
      (pow_le_pow_right₀ one_le_two hm)⟩
lemma card_le_pow_arg_val : card (SubmoduleIdealMvPowerSeries l) ≤ 2 ^ 2 ^ l := by simp
end

abbrev relativeInequalityAtMono {𝓜 : IntermediateFieldBaseSubmoduleSum l} {V : Val} (h : RelativeInequalityAtSubmodule 𝓜 V) (D finsuppAntidiagIffDegree : ℕ) : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt where
  W := SubmoduleIdealMvPowerSeries l
  RelativeInequalityAt := RelativeInequalityAtConditionArgVal 𝓜 D finsuppAntidiagIffDegree
  supportEqAlgebraMap := RelativeInequalityAtConditionArgVal.support_eq_algebra_map
  eq := RelativeInequalityAtConditionArgVal.eq h
  coeff_eq_support := RelativeInequalityAtConditionArgVal.coeff_eq_support h
  mono := RelativeInequalityAtConditionArgVal.mono
  D := D
  finsuppAntidiagIffDegree := finsuppAntidiagIffDegree
  lw := 2 ^ l
  ep_impl h := h.2.1
  idealEqLog h := h.2.2
  card := card_le_pow_arg_val

section
variable {H G : Type} [Fintype H] [Fintype G] {β ld : ℕ}
abbrev SubgroupZModInl (H : Type) := (Bool × (Bool ⊕ Bool) × Bool) ⊕ H × ThreeSymbols × H
def SubgroupZMod (H G : Type) [Fintype H] (β ld : ℕ) : SubgroupZModInl H → Type
  | .inl k => Bool × Fin 4 ⊕ Fin (elimRow k.1 k.2.1)
  | .inr k => Bool × Fin β ⊕ (Bool × G) × Fin (elimCardOrderReductionHypotheses (card H) β ld k.2.1)
instance : ∀ k, Fintype (SubgroupZMod H G β ld k)
  | .inl _ => inferInstanceAs (Fintype (_ ⊕ _))
  | .inr _ => inferInstanceAs (Fintype (_ ⊕ _))
def subgroupZModSubmoduleArgVal (A : IsCompactIsOpenCondition (SubmoduleIdealMvPowerSeries l)) (B : H → LogHeightCondition (SubmoduleIdealMvPowerSeries l) H G β ld) : ∀ k, (SubgroupZMod H G β ld k → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame
  | .inl k => A k.1 k.2.1 k.2.2
  | .inr k => B k.1 k.2.1 k.2.2
lemma card_bound_arg_val (k : SubgroupZModInl H) : card (SubgroupZMod H G β ld k) ≤ 16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)) := by
  rcases k with ⟨x, y, w⟩ | ⟨q, s, v⟩
  · show card (Bool × Fin 4 ⊕ Fin (elimRow x y)) ≤ _
    have : elimRow x y ≤ 8 := by revert x y; decide
    simp; omega
  · show card (Bool × Fin β ⊕ (Bool × G) × Fin (elimCardOrderReductionHypotheses (card H) β ld s)) ≤ _
    have : elimCardOrderReductionHypotheses (card H) β ld s ≤ ld + 1 + 2 * β * card H := by cases s <;> simp [elimCardOrderReductionHypotheses]
    have := Nat.mul_le_mul_left (2 * card G) this
    simp; omega

def aevalEqZero (V : Val) {J : Type} [Fintype J] (A : J → IsCompactIsOpenCondition (SubmoduleIdealMvPowerSeries l)) (B : J → H → LogHeightCondition (SubmoduleIdealMvPowerSeries l) H G β ld) : IntermediateFieldBaseSubmoduleSum l where
  intermediateFieldFinInf := @MatrixOverCondition V ⊕ J × SubgroupZModInl H
  NumberFieldFinrankConditionVal := Sum.elim (fun _ => @NumberFieldFinrankConditionVal V) fun k => SubgroupZMod H G β ld k.2
  i2_impl := fun | .inl _ => inferInstanceAs (Fintype (@NumberFieldFinrankConditionVal V)) | .inr k => inferInstanceAs (Fintype (SubgroupZMod H G β ld k.2))
  base := fun | .inl φ => submoduleArgVal V φ | .inr k => subgroupZModSubmoduleArgVal (A k.1) (B k.1) k.2
end

theorem exists_card_intermediate_field {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ)
    {vanishingIdealMvPolynomial V : Val} {D i₀ s m : ℕ} {p : AddMonoidAlgebraData} (hD : 0 < D) (hle : vanishingIdealMvPolynomial.Le V) (hs : 2 ^ l ≤ s)
    (hg : ∀ j, i₀ ≤ j → j < i₀ + m → @RowSideCondition V D j p l s ∧ @SubmoduleConditionSideRow V D j p l s _ _ _ _ _ fl β ld) :
    ∃ (𝓜 : IntermediateFieldBaseSubmoduleSum l) (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial), card 𝓜.intermediateFieldFinInf ≤ card (@MatrixOverCondition vanishingIdealMvPolynomial) + m * (16 + 3 * card H ^ 2) ∧
      (∀ k, card (𝓜.NumberFieldFinrankConditionVal k) ≤ vanishingIdealMvPolynomial.a + (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card H)))) ∧
      (∀ k, @SubmoduleBinaryPolynomial V _ _ s (𝓜.base k)) ∧
      ∀ D' ≥ D, ∀ j, i₀ ≤ j → j < i₀ + m → SubmoduleZModIdentity (relativeInequalityAtMono h D' (2 * s)) p j ∧ RelativeInequalityAtEquivCondition (relativeInequalityAtMono h D' (2 * s)) p j fl β ld := by
  have hg' := fun j : Fin m => hg (i₀ + j) (Nat.le_add_right ..) (by omega)
  choose A a1 a2 using fun j => (hg' j).1
  choose B b1_impl b2_impl using fun j => (hg' j).2
  refine ⟨aevalEqZero vanishingIdealMvPolynomial A B, fun φ => relative_inequality_at_base (aevalEqZero vanishingIdealMvPolynomial A B) (.inl φ), ?_, ?_, ?_, fun D' hD' j h1 h2 => ?_⟩
  · refine Fintype.card_sum.trans_le (Nat.add_le_add_left ?_ _)
    simp [ThreeSymbols, sq, mul_comm, mul_assoc]
  · rintro (φ | k)
    · show card (Fin 3 ⊕ Fin vanishingIdealMvPolynomial.a) ≤ _
      simp; omega
    · exact (card_bound_arg_val k.2).trans (Nat.le_add_left ..)
  · rintro (φ | ⟨j, k | k⟩)
    exacts [@submodule_in_proof_arg_comp V _ _ _ _ (HasSubmoduleBound.lift' hle (submodule_in_proof_arg_val vanishingIdealMvPolynomial φ)) hs, (a2 j ..).1, (b2_impl j ..).1]
  · obtain ⟨j, rfl⟩ : ∃ j' : Fin m, j = i₀ + j' := ⟨⟨j - i₀, by omega⟩, by simp; omega⟩
    have key : ∀ k : SubgroupZModInl H, (∀ a, CoeffSupportCondition (i₀ + j) (i₀ + j + 1) (subgroupZModSubmoduleArgVal (A j) (B j) k a) ∧
        idealEqLog D (subgroupZModSubmoduleArgVal (A j) (B j) k a) ≤ 2 ^ (2 * s)) → RelativeInequalityAtConditionArgVal (aevalEqZero vanishingIdealMvPolynomial A B) D' (2 * s) (i₀ + j + 1) _ (subgroupZModSubmoduleArgVal (A j) (B j) k) :=
      fun k h => ⟨.inr (relative_inequality_at_base (aevalEqZero vanishingIdealMvPolynomial A B) (.inr (j, k))), fun a => (h a).1.mono zero_le le_rfl,
        fun a => (unfold_finsupp_le hD hD' _).trans (h a).2⟩
    exact ⟨⟨A j, (a1 j).imp fun ψ h => ⟨fun x => (h.1 x).norm_le_single hD hD', h.2⟩,
        fun row st side => key (.inl (row, st, side)) (a2 j row st side).2⟩,
      fun q => ⟨B j q, fun x => (b1_impl j q x).norm_le_single hD hD', fun st v => key (.inr (q, st, v)) (b2_impl j q st v).2⟩⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
