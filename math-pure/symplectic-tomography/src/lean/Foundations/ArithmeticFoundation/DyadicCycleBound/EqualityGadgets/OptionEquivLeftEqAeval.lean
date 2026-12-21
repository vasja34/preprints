-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.Deduction
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.DPort

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)


noncomputable section

variable {l T T' z D₀ finsuppAntidiagIffDegree km σ₁ valOptionEquivLeftEqAeval : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : IntermediateFieldBaseSubmoduleSum l} {vanishingIdealMvPolynomial : Val} {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev existsSubalgebraSingle (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial) (D₀ finsuppAntidiagIffDegree z : ℕ) [Fact (2 ≤ z)] (P : FrameFrameNormData) (p : AddMonoidAlgebraData) (km σ₁ valOptionEquivLeftEqAeval : ℕ) {submoduleSlotsIdle : Type}
    [Fintype submoduleSlotsIdle] (f : (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : SubmoduleFinAttributeCandData :=
  ⟨relativeInequalityAtMono h D₀ finsuppAntidiagIffDegree, submoduleSlotsIdle, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, valOptionEquivLeftEqAeval, f⟩

def ArgDeduction.optionEquivLeftEqAevalEqualityGadgets {A : Type} (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (arg : C → A → BinaryVector T × (Pl ⊕ U)) (φ : C → (A → F) → SubmoduleAddMonoidAlgebraFrame)
    (t₀ : A) : ArgDeduction C A Pl U → Bool → (Option A → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame
  | .inl c, false => fun a => adjoinEqTop (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma ArgDeduction.arg_eq_inl {A : Type} [Fintype A] (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (arg : C → A → BinaryVector T × (Pl ⊕ U))
    (φ : C → (A → F) → SubmoduleAddMonoidAlgebraFrame) (t₀ : A) (a : ArgDeduction C A Pl U × BinaryVector T' → Option A → SubmoduleIdealMvPowerSeries l) :
    ∏ v, ∏ b, ArgDeduction.optionEquivLeftEqAevalEqualityGadgets ε arg φ t₀ v.1 b (a v) = adjoinEqTop (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, ArgDeduction.optionEquivLeftEqAevalEqualityGadgets, ite_apply, Pi.one_apply,
    prod_const_one, mul_one, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_identity]
  rw [mul_comm]
  exact congrArg (· * _) (propext_exacts_eq ⟨fun h c t g => h g (c, t), fun h g c => h c.1 c.2 g⟩)

lemma card_eq_add_option_equiv_left_eq_aeval : card (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial) = vanishingIdealMvPolynomial.a + 3 := by simp [add_comm]

lemma submodule_gt_arg (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial) (hm : 2 * 2 ^ l ≤ finsuppAntidiagIffDegree) (ha : vanishingIdealMvPolynomial.a + 3 ≤ z) {P : FrameFrameNormData} {p : AddMonoidAlgebraData}
    (hV : vanishingIdealMvPolynomial.SubringLamCondition D₀ 0 P.i₀) (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (arg : C → @NumberFieldFinrankConditionVal vanishingIdealMvPolynomial → BinaryVector T × (Pl ⊕ U))
    (rel : C → @MatrixOverCondition vanishingIdealMvPolynomial) {f : (BinaryVector T → Pl → F) → SubmoduleAddMonoidAlgebraFrame}
    (hf : ∀ x, f x = ∑ u : BinaryVector T → U → F, ∏ g, ∏ c, @MatrixOverCondition.ev vanishingIdealMvPolynomial (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (ArgDeduction C (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial) Pl U)} {ρ : Equiv.Perm (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial)} (s1 : ∀ p, ArgDeduction.inrGtDeduction arg (σ p) = ArgDeduction.inrGtDeduction arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) → ∀ p q, ArgDeduction.inrGtDeduction arg q = ArgDeduction.inrGtDeduction arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') (TwoFamGenSymData : (Empty → F) → Prop)
    {f' : (Pl × BinaryVector T' → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    MvPolynomialMvPolynomialIdentity (existsSubalgebraSingle h D₀ finsuppAntidiagIffDegree z P p km σ₁ valOptionEquivLeftEqAeval f') 0 (card (ArgDeduction C (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial) Pl U × BinaryVector T') * (vanishingIdealMvPolynomial.a + 6)) TwoFamGenSymData (fun _ => f')
      fun _ (a : ArgDeduction C (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial) Pl U × BinaryVector T' → Option (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial) → SubmoduleIdealMvPowerSeries l) =>
        adjoinEqTop ((∀ p g, a (p, g) none = a (σ p, g + (ArgDeduction.existsMvPolynomialAeval ε arg p - ArgDeduction.existsMvPolynomialAeval ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (ArgDeduction.aevalIdentityDeduction ρ p, g) (some r)) := by
  have z2Impl := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => ArgDeduction.mulEqDiagonal v i, fun v b _ => ArgDeduction.optionEquivLeftEqAevalEqualityGadgets ε arg (fun c => @MatrixOverCondition.ev vanishingIdealMvPolynomial (rel c))
    (.inl 0) v.1 b, by simp [RealDepData.logHeightLeFinrankPreLam]; omega, by simp [RealDepData.logHeightLeFinrankPreLam]; omega,
    fun _ _ => (IdealMvPowerSeries.const _).mono (by simp [RealDepData.logHeightLeFinrankPreLam]) zero_le, fun _ _ => (IdealMvPowerSeries.const _).mono (by simp [RealDepData.logHeightLeFinrankPreLam]) zero_le,
    ?_, fun κ _ => ?_, fun κ o => ArgDeduction.exists_inr_inl_deduction o, fun κ x => ?_⟩
  · rintro ⟨c | c, g⟩ (_ | _) _
    · exact RelativeInequalityAtConditionArgVal.eq h ..
    · simp only [ArgDeduction.optionEquivLeftEqAevalEqualityGadgets]
      split_ifs
      exacts [RelativeInequalityAtConditionArgVal.card_eq_algebra_map h hV hm (rel c.1) some _, RelativeInequalityAtConditionArgVal.ack_membership]
    all_goals exact RelativeInequalityAtConditionArgVal.ack_membership
  · refine (sum_le_card_nsmul _ _ (card (Option (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial)) + card Bool) fun v _ =>
      add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    rw [Fintype.card_option, card_eq_add_option_equiv_left_eq_aeval, Fintype.card_bool]
    exact le_rfl
  · dsimp only
    rw [hf', hf]
    simp only [← ArgDeduction.arg_inl_eq_elim ε arg x (fun c => @MatrixOverCondition.ev vanishingIdealMvPolynomial (rel c)) (.inl 0)]
    refine (ArgDeduction.arg_inl_eq_deduction ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, @MatrixOverCondition.ev vanishingIdealMvPolynomial (rel c) fun r =>
      a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)).trans (sum_congr rfl fun a _ => ?_)
    rw [prod_mul_distrib, prod_identity, ArgDeduction.arg_eq_inl, ← mul_assoc, mul_right_comm, mul_identity_tactic_sign_type, mul_identity_tactic_sign_type]
    exact congrArg (· * _) (propext_exacts_eq ⟨fun k => ⟨⟨k.1, k.2⟩, k.3, k.4⟩, fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩⟩)

lemma card_bound_option_equiv_left_eq_aeval {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y) (hU : card U ≤ y)
    (hC : card C ≤ y) : card (ArgDeduction C A Pl U) ≤ 2 * card A * y := by
  have := Nat.mul_le_mul_right (card A) hC
  have := Nat.mul_le_mul_right y hA
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith

theorem elim_inr_option_equiv_left_eq_aeval (h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial) (hm : 2 * 2 ^ l ≤ finsuppAntidiagIffDegree) (ha : vanishingIdealMvPolynomial.a + 3 ≤ z) {P : FrameFrameNormData} {p : AddMonoidAlgebraData}
    (hV : vanishingIdealMvPolynomial.SubringLamCondition D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D) (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (BinaryVector T → Pl → F) → SubmoduleAddMonoidAlgebraFrame} (hf : @SubalgebraVal vanishingIdealMvPolynomial _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ T'))) :
    SubmoduleOrderReductionHypotheses (existsSubalgebraSingle h D₀ finsuppAntidiagIffDegree z P p km σ₁ valOptionEquivLeftEqAeval fun x : Pl × BinaryVector T' → SubmoduleIdealMvPowerSeries l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (vanishingIdealMvPolynomial.a + 3) (2 * (vanishingIdealMvPolynomial.a + 3) * y) T' B (B ^ 2) := by
  obtain ⟨U, C, _, _, arg, rel, h1, h2, h3⟩ := hf
  obtain ⟨σ, s1, s2⟩ := exists_equiv_perm_deduction (ArgDeduction.inrGtDeduction arg)
  obtain ⟨ρ, r2⟩ := exists_equiv_perm (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (le_trans (by simp) hD)
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨α, hα⟩ : ∃ α, α = vanishingIdealMvPolynomial.a + 3 := ⟨_, rfl⟩
  let en : Fin α ≃ @NumberFieldFinrankConditionVal vanishingIdealMvPolynomial := (Fintype.equivFinOfCardEq (card_eq_add_option_equiv_left_eq_aeval.trans hα.symm)).symm
  have hY : card (ArgDeduction C (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial) Pl U) ≤ 2 * α * y := by
    simpa only [card_eq_add_option_equiv_left_eq_aeval, hα] using card_bound_option_equiv_left_eq_aeval (A := @NumberFieldFinrankConditionVal vanishingIdealMvPolynomial) (card_eq_add_option_equiv_left_eq_aeval ▸ Nat.le_add_left ..) hy hP h1 h2
  have hX : card (ArgDeduction C (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial) Pl U × BinaryVector T') * α ≤ 2 * (α ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by simp : _ ≤ 2 ^ T'))).trans_eq (by ring)
  have hS := submodule_gt_arg (km := km) (σ₁ := σ₁) (valOptionEquivLeftEqAeval := valOptionEquivLeftEqAeval) (p := p) h hm ha hV ε arg rel h3 s1 s2 r2 (ValuationCondition σ₁ nofun)
    fun _ => rfl
  rw [← hα] at hB ha ⊢
  generalize hN : card (ArgDeduction C (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial) Pl U × BinaryVector T') = toExtInProof at hX hS
  have hB' : card D * (toExtInProof * α) ≤ B := hB ▸ Nat.mul_le_mul_left _ hX
  have frameOptionEquivLeftEqAeval : 4 * (toExtInProof * α) ≤ B := (Nat.mul_le_mul_right _ hD).trans hB'
  have hl : ∀ k, cond (β k) α 1 ≤ α := fun k => by cases β k; exacts [by simp; omega, le_rfl]
  let π : Bool → Equiv.Perm (ArgDeduction C (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial) Pl U × BinaryVector T') := fun b => Equiv.prodShear (cond b (ArgDeduction.aevalIdentityDeduction ρ) σ) fun p =>
    Equiv.addRight (cond b 0 (ArgDeduction.existsMvPolynomialAeval ε arg p - ArgDeduction.existsMvPolynomialAeval ε arg (σ p)))
  let cell : Bool → Fin z → Option (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial) := fun b j =>
    cond b (if e : j.1 < α then some (en ⟨j, e⟩) else none) none
  refine ⟨_, _, ⟨(.inr none, 0)⟩, fun k => π (β k), card D * (toExtInProof * α ^ 2), ?_, ⟨_, _, .refl _, hY, fun k =>
    add_identity_unfold.2 ⟨_, fun p => cond (β k) 0 (ArgDeduction.existsMvPolynomialAeval ε arg p - ArgDeduction.existsMvPolynomialAeval ε arg (σ p)), fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@NumberFieldFinrankConditionVal vanishingIdealMvPolynomial), inferInstance, inferInstance, fun k _ => cell (β k), fun k _ _ => cond (β k) α 1, nofun,
      _, by simp, DepSubmoduleSubgroupEquivDepData.refl_impl _, (hS.mono le_rfl ?_).congr fun ω a => propext_exacts_eq ?_, fun _ _ => MonoCondition.const _,
      fun k _ _ => ?_, fun ω _ => ?_⟩, ?_⟩
  · rw [hN, Nat.cast_le]
    nlinarith [Nat.zero_le (toExtInProof * vanishingIdealMvPolynomial.a)]
  · nlinarith [Nat.zero_le (toExtInProof * vanishingIdealMvPolynomial.a)]
  · refine (hβ.forall (p := fun b => ∀ o (j : Fin z), j.1 < cond b α 1 →
      a o (cell b j) = a (π b o) (cell b j))).symm.trans (Bool.forall_bool.trans (and_congr ?_ ?_))
    · exact ⟨fun k p g => k (p, g) ⟨0, by omega⟩ one_pos, fun k o _ _ => k o.1 o.2⟩
    · refine ⟨fun k p g r => ?_, fun k o j hj => ?_⟩
      · simpa [cell, π] using k (p, g) ⟨en.symm r, (en.symm r).2.trans_le ha⟩ (en.symm r).2
      · simpa [cell, π, show j.1 < α from hj] using k o.1 o.2 (en ⟨j, hj⟩)
  · exact hl k
  · refine (sum_le_card_nsmul _ _ (toExtInProof * α ^ 2 : ℝ) fun k _ => (sum_le_card_nsmul _ _ (α ^ 2 : ℝ) fun o _ => ?_).trans
      (by rw [card_univ, hN, nsmul_eq_mul])).trans (by rw [card_univ, nsmul_eq_mul])
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hl k)) 2
  · rw [hN]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hB') 2)
    push_cast
    ring

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
