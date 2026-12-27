-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.DPort
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.SideRow
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.NormLeSingle
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.OptionEquivLeftEqAeval
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.SomeCardFilterValLt
import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.PairFilterLogUpdateCommData

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

def SubmoduleLabCondition {l} (𝓜 : IntermediateFieldBaseSubmoduleSum l) (P : FrameFrameNormData) (k σ₁ a I n : ℕ) {submoduleSlotsIdle : Type} [Fintype submoduleSlotsIdle] (f : (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (R X Λ C submoduleMatrixSubmoduleSubmoduleCondition : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C) (_ : Fintype submoduleMatrixSubmoduleSubmoduleCondition)
    (st : X → Λ → (R → F) → Option (Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool))) (op : X → C → (R → F) → (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame)
    (lab : R → Option (ℕ × Bool)) (V : (R → F) → (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame), DepSubmoduleSubgroupEquivDepData P k f lab V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card submoduleMatrixSubmoduleSubmoduleCondition ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, DecCardCondition (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, DecCardCondition (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.RelativeInequalityAt Λ (op v c κ)) ∧
    (∀ κ, ValuationCondition σ₁ lab κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : submoduleMatrixSubmoduleSubmoduleCondition → SubmoduleIdealMvPowerSeries l, adjoinEqTop (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → SubmoduleIdealMvPowerSeries l, adjoinEqTop (∀ i, IsSaturatedImpl (Sum.elim x fun t => y t.1) (st v i κ) (w i)) * ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop :=
  ∀ (vanishingIdealMvPolynomial V : Val) (D i₀ l s I : ℕ) (p : AddMonoidAlgebraData), 0 < D → vanishingIdealMvPolynomial.Le V → vanishingIdealMvPolynomial.SubringLamCondition D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I → vanishingIdealMvPolynomial.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @RowSideCondition V D j p l s ∧ @SubmoduleConditionSideRow V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : IntermediateFieldBaseSubmoduleSum l, card 𝓜.intermediateFieldFinInf ≤ card (@MatrixOverCondition vanishingIdealMvPolynomial) + a * I ∧ (∀ k, card (𝓜.NumberFieldFinrankConditionVal k) ≤ vanishingIdealMvPolynomial.a + a) ∧
      (∀ k, @SubmoduleBinaryPolynomial V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (Pl : Type) [Fintype Pl] (P : FrameFrameNormData), 1 ≤ y →
        card Pl ≤ y → n = (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ T' → (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.frameInProof.D → P.i₀ = i₀ → P.frameInProof.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.frameInProof.s ≤ P.h →
        p.SignIdentityWittVectorCondition P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (BinaryVector T → Pl → F) → SubmoduleAddMonoidAlgebraFrame, @SubalgebraVal vanishingIdealMvPolynomial _ _ y f → SubmoduleLabCondition 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × BinaryVector T' → SubmoduleIdealMvPowerSeries l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma lab_scale_flat {p : FrameFrameNormData} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → SubmoduleAddMonoidAlgebraFrame}
    {lab : R → Option (ℕ × Bool)} {V : (R → F) → X → SubmoduleAddMonoidAlgebraFrame} (H : DepSubmoduleSubgroupEquivDepData p k f lab V) (he : ∀ κ x, CoeffSupportCondition 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.frameInProof.Flat p.i₀ (p.i₀ + (k + k')) p.h) : DepSubmoduleSubgroupEquivDepData p (k + k') f lab V := by
  induction k' with
  | zero => exact H
  | succ n ih =>
    exact (ih ⟨hF.1, hF.2.1, fun j h1 h2 => hF.2.2 j h1 (by omega)⟩).sum_small_gt hF fun κ x => (he κ x).mono le_rfl (by omega)

private lemma val_dual {l D₀ finsuppAntidiagIffDegree z k k' km σ₁ valOptionEquivLeftEqAeval nR N K oneLeMulOfOneLeOfOneLe s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : IntermediateFieldBaseSubmoduleSum l} {vanishingIdealMvPolynomial : Val}
    {h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial} {submoduleSlotsIdle D : Type} [Fintype submoduleSlotsIdle] [Fintype D] {Γ : RealDepData (Fin z) z} {P : FrameFrameNormData} {p : AddMonoidAlgebraData}
    {f : (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame}
    (H : SubmoduleOrderReductionHypotheses ⟨relativeInequalityAtMono h D₀ finsuppAntidiagIffDegree, submoduleSlotsIdle, z, Γ, P, p, k, km, σ₁, valOptionEquivLeftEqAeval, f⟩ 0 D nR N K oneLeMulOfOneLeOfOneLe s (B / 2 ^ I) ((B' / 2 ^ I) ^ 2))
    (hF : P.frameInProof.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n) (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)) (h5 : N + 4 * B' ≤ a * I * n)
    (h6Impl : 2 * B' ≤ a * n) : SubmoduleLabCondition 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, a1, -, ⟨R, Λ, _, _, cl, m, lab, V, a2, hR, ⟨C, _, st, op, b1_impl, b2_impl, b3_impl, b4_impl, point_submodule_le_pow, phiInProof, phiTransfer, aclInProof⟩,
    a3, -, a4Impl⟩, ackBoundPostCarrier⟩ := H
  dsimp only at *
  have c0 : Γ.logHeightLeFinrankPreLam 0 = Γ.S + 1 := by simp [RealDepData.logHeightLeFinrankPreLam]
  have c3Impl : Γ.logHeightLeFinrankPreLam 0 ≤ 2 ^ (a * I) := by omega
  have ofNatCond : z ^ (0 + 2) ≤ 2 ^ (a * I) := le_of_add_le_right h4
  have c1 : 2 ^ I * card X ≤ B := by
    rw [le_div_iff₀' (by positivity)] at a1
    exact_mod_cast a1
  have c2 : ∀ κ, ValuationCondition σ₁ lab κ → 2 ^ I * ∑ k, ∑ o, m k o κ ≤ B' := fun κ hκ =>
    sum_le_b_some_card_filter_val_lt (a4Impl κ hκ) (by exact_mod_cast ackBoundPostCarrier)
  have he : ∀ κ x, CoeffSupportCondition 0 (P.i₀ + k) (V κ x) := fun κ x => aclInProof κ x ▸ CoeffSupportCondition.mpr_in_proof fun a _ =>
    (CoeffSupportCondition.inl_mem_inr fun v _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (CoeffSupportCondition.inl_mem_inr fun j _ => (point_submodule_le_pow v j κ).2.1 _)).mul (SignTypeExactsCondition.adjoin_eq_top _).ep_impl
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => LatticeIndexCardCarrierCoordinate.submoduleSomeCardFilterValLt π (m · · κ) (st · · κ) v i,
    fun v j κ => LatticeIndexCardCarrierCoordinate.submoduleAdjoinEqTop π cl (m · · κ) (op · · κ) v j, lab, V, lab_scale_flat hR he k' hF, a2.trans h1, le_trans ?_ h2,
    c1.trans h3, by simp; omega, by simp; omega, ?_, ?_, ?_, fun κ hκ => ⟨?_, ?_⟩,
    fun κ o => LatticeIndexCardCarrierCoordinate.submodule_eq_inl _ _ _ (phiTransfer κ o), fun κ t => LatticeIndexCardCarrierCoordinate.submodule_ne_inr .., fun κ x => (aclInProof κ x).trans ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    gcongr
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans c1
  · rintro v (i | i)
    exacts [(IdealMvPowerSeries.map (b3_impl v i) (Option.map (·.map Sum.inl))).pow_le_pow_iff_right_one_lt_two c3Impl c3Impl,
      (IdealMvPowerSeries.map (a3 ..) (LatticeIndexCardCarrierCoordinate.submoduleEqualityGadgets π submoduleSlotsIdle v i)).pow_le_pow_iff_right_one_lt_two ofNatCond c3Impl]
  · rintro v (i | i)
    exacts [(IdealMvPowerSeries.map (b4_impl v i) fun f (w : _ ⊕ _ → _) => f fun i => w (.inl i)).pow_le_pow_iff_right_one_lt_two c3Impl c3Impl,
      (IdealMvPowerSeries.map (a3 ..) (LatticeIndexCardCarrierCoordinate.submoduleElim cl (SubmoduleIdealMvPowerSeries l) i)).pow_le_pow_iff_right_one_lt_two ofNatCond c3Impl]
  · rintro v (i | i) κ
    · exact ((point_submodule_le_pow v i κ).support_eq_algebra_map fun j => some (Sum.inl j)).1
    · simp only [LatticeIndexCardCarrierCoordinate.submoduleAdjoinEqTop, LatticeIndexCardCarrierCoordinate.submoduleElim, Sum.elim_inr]
      split_ifs
      exacts [(RelativeInequalityAtConditionArgVal.eq (D := D₀) (finsuppAntidiagIffDegree := finsuppAntidiagIffDegree) (i := 0) h ..).1, .inl rfl]
  · have k1Impl := (Nat.le_mul_of_pos_left _ (by positivity)).trans (c2 κ hκ)
    have k2Impl := LatticeIndexCardCarrierCoordinate.finsupp_le_card π cl (m · · κ) (st · · κ) (op · · κ)
    have k3 := phiInProof κ hκ
    rw [← dep_identity_cond_nonempty_of_card_le, ← dep_identity_cond_nonempty_of_card_le]
    exact k2Impl.trans (by omega)
  · rw [← dep_identity_cond_nonempty_of_card_le]
    refine (Nat.mul_le_mul_left _ (LatticeIndexCardCarrierCoordinate.submodule_gt_some_card_filter_val_lt π (m · · κ) (st · · κ))).trans ?_
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 (c2 κ hκ)).trans h6Impl
  · exact LatticeIndexCardCarrierCoordinate.value_impl π cl (m · · κ) (st · · κ) (op · · κ) x

private lemma measurable_set_le_volume {hyp : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt → AddMonoidAlgebraData → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ} (hD : 4 ≤ card D)
    (h : InjInjectivePadicValNatData hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a) (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} {vanishingIdealMvPolynomial : Val} (hM : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial) {p : AddMonoidAlgebraData} {P : FrameFrameNormData}
    (hV : vanishingIdealMvPolynomial.SubringLamCondition P.frameInProof.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : vanishingIdealMvPolynomial.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (relativeInequalityAtMono hM P.frameInProof.D (2 * s)) p j) {T' T y n σ₁ : ℕ}
    (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ T') (hT : (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.frameInProof.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.frameInProof.s ≤ P.h)
    (hp : p.SignIdentityWittVectorCondition P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (BinaryVector T → Pl → F) → SubmoduleAddMonoidAlgebraFrame} (hφ : @SubalgebraVal vanishingIdealMvPolynomial _ _ y φ) :
    SubmoduleLabCondition 𝓜 P ((e + 1) * I) σ₁ a I n fun x : Pl × BinaryVector T' → SubmoduleIdealMvPowerSeries l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  obtain ⟨z, S⟩ : ∃ z, PairFilterLogUpdateCommData c (card D) a I z := ⟨_, sqrt_bound hI a1⟩
  have : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hs'⟩ := log_bound a3 (Nat.le_add_left ..) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have scale : ∀ {t u}, t ≤ 2 ^ (a * I) → u = t * n → u ≤ 2 ^ (a * I) * n := fun h e =>
    e.trans_le (Nat.mul_le_mul_right _ h)
  have b0Impl : 0 + c * I * B * z ≤ 2 ^ (a * I) * n := scale S.index (by rw [hB]; ring)
  have b1_impl : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := scale S.cells (by rw [hB]; ring)
  have b2_impl : c * 2 ^ I * (z * σ₁) ≤ B :=
    calc c * 2 ^ I * (z * σ₁) = c * 2 ^ I * z * σ₁ := by ring
      _ ≤ n := (Nat.mul_le_mul_right _ S.inlUniformBounds).trans hσ
      _ ≤ B := by rw [hB]; nlinarith
  have b3_impl : card D * (B * z) ≤ 2 ^ (a * I) * n := scale S.tags (by rw [hB]; ring)
  have algebraMapIdentityScaleFlat : (e + 1) * I = 0 + e * I + I := by ring
  obtain ⟨Γ, hΓ, H⟩ := h I (existsSubalgebraSingle hM P.frameInProof.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _) _ _ _ _ s' B
    ⟨rfl, hF, hc, hp⟩ hg (algebraMapIdentityScaleFlat.ge.trans' (Nat.le_add_right ..)) (S.load _ hα) hs' b0Impl b1_impl b2_impl
    (elim_inr_option_equiv_left_eq_aeval hM (Nat.mul_le_mul_left 2 hs) (hα.trans S.arity) hV hD ε hy hP hφ (hn ▸ hB))
  have b4_impl : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I) := le_trans (by gcongr) S.last
  rw [← Nat.cast_mul] at H
  rw [algebraMapIdentityScaleFlat] at hF ⊢
  have hB' : B = card D * 2 * n := by rw [hB]; ring
  refine val_dual (h := hM) H hF b0Impl b3_impl ?_ b4_impl ?_ ?_
  all_goals
    rw [hB']
    generalize card D * 2 = d at a2
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans a2)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a2))
    linarith [Nat.mul_le_mul_left (d * n) hI, Nat.mul_le_mul_left (c * (d * n)) hI]
  · refine le_trans ?_ (Nat.mul_le_mul_right _ a2)
    rw [mul_assoc, add_mul, mul_assoc]
    omega

theorem s_mem_eval (hR : EquivPermConditionOrderReductionHypotheses) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (BinaryVector k))
    (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, h⟩ := hR C
  refine ⟨n, k₀, fun k hk G _ fl β ld g1 g2 continuousLinearMapInProof subgroupIsomorphic => ?_⟩
  obtain ⟨D, _, c, f, e, hD, h⟩ := h k hk G fl β ld g1 g2 continuousLinearMapInProof subgroupIsomorphic
  obtain ⟨a, a1, a2, a3, a4Impl, ackBoundPostCarrier⟩ : ∃ a, (c + 3) * (2 * c + 2 * card D + 20) ≤ a ∧ (5 * c + 1) * (card D * 2) ≤ a ∧
      c + f + 1 ≤ a ∧ (e + 1) * (16 + 3 * card (BinaryVector k) ^ 2) ≤ a ∧
      16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (BinaryVector k))) ≤ a := by
    have key : ∀ t₁ t₂ t₃ t₄ t₅ : ℕ, ∃ a, t₁ ≤ a ∧ t₂ ≤ a ∧ t₃ ≤ a ∧ t₄ ≤ a ∧ t₅ ≤ a := fun t₁ t₂ t₃ t₄ t₅ =>
      ⟨t₁ + t₂ + t₃ + t₄ + t₅, by omega⟩
    exact key ..
  refine ⟨a, e + 1, by omega, by omega, fun vanishingIdealMvPolynomial V D₀ i₀ l s I p hFactorialIdentity hle hV hs hI hα hg => ?_⟩
  obtain ⟨𝓜, hM, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := exists_card_intermediate_field fl β ld hFactorialIdentity hle hs hg
  refine ⟨𝓜, m1.trans (Nat.add_le_add_left ?_ _), fun k => (prodEqMul k).trans (Nat.add_le_add_left ackBoundPostCarrier _), maxLeMaxRightMap, ?_⟩
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ a4Impl
  rintro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ polynomialSignTypeDivLeDivLeft rfl hF hc hp φ hφ
  exact measurable_set_le_volume hD h a1 a2 (by omega) hM
    (fun t => ⟨(hV t).1, (hV t).2.1, fun v => ((hV t).2.2 v).trans (Nat.cast_le.2 polynomialSignTypeDivLeDivLeft)⟩) hs hI hα (modelInProof _ polynomialSignTypeDivLeDivLeft) ε hy hP
    hn hT hσ hF hc hp hφ

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
