-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.CondNonemptyOfCardLe

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

structure ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt where
  W : Type
  [i1_impl : Fintype W] [i2_impl : Zero W]
  RelativeInequalityAt : ℕ → ∀ Λ : Type, ((Λ → W) → SubmoduleAddMonoidAlgebraFrame) → Prop
  supportEqAlgebraMap : ∀ {i Λ Λ' f}, RelativeInequalityAt i Λ f → ∀ r : Λ → Option Λ', RelativeInequalityAt i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), RelativeInequalityAt i Λ fun a => adjoinEqTop (a j = a k)
  coeff_eq_support : ∀ {i Λ} (c : SubmoduleAddMonoidAlgebraFrame), c = 0 ∨ c = 1 → RelativeInequalityAt i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → RelativeInequalityAt i Λ f → RelativeInequalityAt i' Λ f
  D : ℕ
  finsuppAntidiagIffDegree : ℕ
  lw : ℕ
  ep_impl : ∀ {i Λ f}, RelativeInequalityAt i Λ f → ∀ a, CoeffSupportCondition 0 i (f a)
  idealEqLog : ∀ {i Λ f}, RelativeInequalityAt i Λ f → ∀ a, idealEqLog D (f a) ≤ 2 ^ finsuppAntidiagIffDegree
  card : card W ≤ 2 ^ lw
attribute [instance] ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt.i1_impl ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt.i2_impl
abbrev ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt.at (𝓕 : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt) (i : ℕ) : ZeroRelativeInequalityAtSubmodule := ⟨𝓕.W, 𝓕.RelativeInequalityAt i, 𝓕.supportEqAlgebraMap, 𝓕.eq, 𝓕.coeff_eq_support⟩

structure SubmoduleFinAttributeCandData where
  𝓕 : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt
  submoduleSlotsIdle : Type
  [fin : Fintype submoduleSlotsIdle]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : RealDepData (Fin z) z
  P : FrameFrameNormData
  p : AddMonoidAlgebraData
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (submoduleSlotsIdle → 𝓕.W) → SubmoduleAddMonoidAlgebraFrame
attribute [instance] SubmoduleFinAttributeCandData.hz SubmoduleFinAttributeCandData.fin
abbrev SubmoduleFinAttributeCandData.relativeInequalityAtEqualityGadgets (𝒜 : SubmoduleFinAttributeCandData) : ZeroRelativeInequalityAtSubmodule := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev SubmoduleFinAttributeCandData.W (𝒜 : SubmoduleFinAttributeCandData) := 𝒜.𝓕.W
abbrev SubmoduleFinAttributeCandData.RelativeInequalityAt (𝒜 : SubmoduleFinAttributeCandData) := 𝒜.𝓕.RelativeInequalityAt (𝒜.P.i₀ + 𝒜.k)
abbrev SubmoduleFinAttributeCandData.up (𝒜 : SubmoduleFinAttributeCandData) (c : ℕ) : SubmoduleFinAttributeCandData := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev SubmoduleFinAttributeCandData.next (𝒜 : SubmoduleFinAttributeCandData) (e : ℕ) : SubmoduleFinAttributeCandData := { 𝒜 with k := 𝒜.k + e }
def SubmoduleFinAttributeCandData.SubringLamCondition (𝒜 : SubmoduleFinAttributeCandData) : Prop := 𝒜.𝓕.D = 𝒜.P.frameInProof.D ∧ 𝒜.P.frameInProof.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.finsuppAntidiagIffDegree + 𝒜.p.m + 3) + 𝒜.P.frameInProof.s ≤ 𝒜.P.h ∧ 𝒜.p.SignIdentityWittVectorCondition 𝒜.P.h (𝒜.P.Q * 𝒜.nb) 𝒜.P.σ
def ValuationCondition {R : Type} [Fintype R] (σ₁ : ℕ) (lab : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j, logLeFinrank lab κ j ≤ σ₁

variable {𝒜 : SubmoduleFinAttributeCandData} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ]
  {c c' N N' : ℕ}

def MvPolynomialMvPolynomialIdentity (𝒜 : SubmoduleFinAttributeCandData) (c N : ℕ) (TwoFamGenSymData : (R → F) → Prop) (V : (R → F) → (𝒜.submoduleSlotsIdle → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame)
    (SubmoduleParSubalgebraMatrixBindData : (R → F) → (X → Λ → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.submoduleSlotsIdle))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame), card Λ ≤ 𝒜.Γ.logHeightLeFinrankPreLam c ∧ card C ≤ 𝒜.Γ.logHeightLeFinrankPreLam c ∧
    (∀ v i, SubringAlgebraicNumbers 𝒜.Γ c (st v i)) ∧ (∀ v j, SubringAlgebraicNumbers 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.RelativeInequalityAt _ (op v j κ)) ∧
    (∀ κ, TwoFamGenSymData κ → ∑ v, (subgroupEquivEval (st v · κ ≠ none) + subgroupEquivEval (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * SubmoduleParSubalgebraMatrixBindData κ a

variable {SubmoduleParSubalgebraMatrixBindData : (R → F) → (X → Λ → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame} {TwoFamGenSymData : (R → F) → Prop} {V : (R → F) → (𝒜.submoduleSlotsIdle → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame}
lemma MvPolynomialMvPolynomialIdentity.mono (h : MvPolynomialMvPolynomialIdentity 𝒜 c N TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData) (hc : c ≤ c') (hN : N ≤ N') : MvPolynomialMvPolynomialIdentity 𝒜 c' N' TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6Impl, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (pow_bound_le hc), h2.trans (pow_bound_le hc), fun v i => (h3 v i).mono hc,
    fun v i => (h4 v i).mono hc, h5, fun κ hκ => (h6Impl κ hκ).trans hN, h7⟩
lemma MvPolynomialMvPolynomialIdentity.up (h : MvPolynomialMvPolynomialIdentity 𝒜 c N TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData) : MvPolynomialMvPolynomialIdentity (𝒜.up c) 0 N TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [RealDepData.up, RealDepData.logHeightLeFinrankPreLam]), h2.trans (by simp [RealDepData.up, RealDepData.logHeightLeFinrankPreLam]),
    fun v i => (h3 v i).up, fun v i => (h4 v i).up, h5⟩
lemma MvPolynomialMvPolynomialIdentity.congr (h : MvPolynomialMvPolynomialIdentity 𝒜 c N TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData) {finrankRelativeInequalityAt} (e : ∀ ω a, finrankRelativeInequalityAt ω a = SubmoduleParSubalgebraMatrixBindData ω a) : MvPolynomialMvPolynomialIdentity 𝒜 c N TwoFamGenSymData V finrankRelativeInequalityAt := by
  rwa [funext₂ e]
lemma lab_le_elim (lab : R → Option (ℕ × Bool)) (lab' : R' → Option (ℕ × Bool)) (ω : R ⊕ R' → F) (j : ℕ × Bool) :
    logLeFinrank lab (fun r => ω (.inl r)) j ≤ logLeFinrank (Sum.elim lab lab') ω j :=
  card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn
lemma ValuationCondition.from_cols_gt {σ₁ : ℕ} {lab : R → Option (ℕ × Bool)} {lab' : R' → Option (ℕ × Bool)} {ω : R ⊕ R' → F}
    (h : ValuationCondition σ₁ (Sum.elim lab lab') ω) : ValuationCondition σ₁ lab fun r => ω (.inl r) :=
  fun j => (lab_le_elim lab lab' ω j).trans (h j)
lemma ValuationCondition.aeval_iff (σ₁ : ℕ) (lab : R → Option (ℕ × Bool)) : ValuationCondition σ₁ lab 0 := fun j => by simp [logLeFinrank]

private lemma prod_le_card_relative_inequality_at {𝓕 : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → SubmoduleAddMonoidAlgebraFrame) (h : ∀ v j, 𝓕.RelativeInequalityAt i _ (op v j)) (a : X → Λ → 𝓕.W) :
    idealEqLog 𝓕.D ((∏ v, adjoinEqTop (t v) * ∏ j, op v j (a v)) * adjoinEqTop q) ≤ 2 ^ (card X * card C * 𝓕.finsuppAntidiagIffDegree) := by
  have node : ∀ v, idealEqLog 𝓕.D (adjoinEqTop (t v) * ∏ j, op v j (a v)) ≤ 2 ^ (card C * 𝓕.finsuppAntidiagIffDegree) := fun v =>
    calc _ ≤ idealEqLog 𝓕.D (adjoinEqTop (t v)) * idealEqLog 𝓕.D (∏ j, op v j (a v)) := mul_le_card
      _ ≤ 1 * ∏ j, idealEqLog 𝓕.D (op v j (a v)) :=
        mul_le_mul (one_bound_add_monoid_algebra_sign_type _) (prod_bound ..) (value_nonneg ..) zero_le_one
      _ ≤ 1 * ∏ _j : C, (2 : ℝ) ^ 𝓕.finsuppAntidiagIffDegree :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => value_nonneg ..) fun j _ => 𝓕.idealEqLog (h v j) _) zero_le_one
      _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]
  calc _ ≤ idealEqLog 𝓕.D (∏ v, adjoinEqTop (t v) * ∏ j, op v j (a v)) * idealEqLog 𝓕.D (adjoinEqTop q) := mul_le_card
    _ ≤ (∏ v, idealEqLog 𝓕.D (adjoinEqTop (t v) * ∏ j, op v j (a v))) * 1 :=
      mul_le_mul (prod_bound ..) (one_bound_add_monoid_algebra_sign_type _) (value_nonneg ..) (prod_nonneg fun _ _ => value_nonneg ..)
    _ ≤ (∏ _v : X, (2 : ℝ) ^ (card C * 𝓕.finsuppAntidiagIffDegree)) * 1 :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => value_nonneg ..) fun v _ => node v) zero_le_one
    _ = _ := by rw [mul_one, prod_const, card_univ, ← pow_mul, mul_comm, mul_assoc]

private lemma card_bound_relative_inequality_at (𝓕 : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_add, ← pow_mul, mul_comm _ 𝓕.lw,
    pow_mul 2 𝓕.lw, mul_comm (card X)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left 𝓕.card _)

theorem MvPolynomialMvPolynomialIdentity.polynomial_identity_planar_tensor_families {U B : Type} [Fintype U] [Fintype B] {lab : R → Option (ℕ × Bool)} (ok : 𝒜.SubringLamCondition) (hk : 𝒜.k < 𝒜.km)
    (hR : DepSubmoduleSubgroupEquivDepData 𝒜.P 𝒜.k 𝒜.f lab V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W) → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → ThreeSymbols → SubmoduleAddMonoidAlgebraFrame) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F) → SubmoduleAddMonoidAlgebraFrame)
    (hg : ∀ κ a u, ConstVarSaturationData 𝒜.P.frameInProof.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, adjoinEqTop (∀ c, b (.inl c) = adjoinEqTop (s = some c)) * g' κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.logHeightLeFinrankPreLam c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : MvPolynomialMvPolynomialIdentity 𝒜 c N (ValuationCondition 𝒜.σ₁ lab) V fun κ a => adjoinEqTop (q κ a) * ∏ u, adjoinEqTop (I κ a u)) :
    ∃ V', DepSubmoduleSubgroupEquivDepData 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim lab fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      MvPolynomialMvPolynomialIdentity (𝒜.next 1) c N (ValuationCondition 𝒜.σ₁ (Sum.elim lab fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => adjoinEqTop (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hΛ, hC, one_mem_pow, pow_bound_in_proof, isIntegralRelativeInequalityAt, hN, hPowBoundRelativeInequalityAt, hV⟩ := h
  obtain ⟨hD, hF, hc, elimSymSignIdentityWittVectorCondition⟩ := ok
  let M : (R → F) → (𝒜.submoduleSlotsIdle → 𝒜.W) → (X → Λ → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame := fun κ x a =>
    (∏ v, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * adjoinEqTop (q κ a)
  have hep : ∀ κ x a, CoeffSupportCondition 0 (𝒜.P.i₀ + 𝒜.k) (M κ x a) := fun κ x a =>
    (CoeffSupportCondition.inl_mem_inr fun v _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (CoeffSupportCondition.inl_mem_inr fun j _ => 𝒜.𝓕.ep_impl (isIntegralRelativeInequalityAt v j κ) _)).mul (SignTypeExactsCondition.adjoin_eq_top _).ep_impl
  have hCardEqMulLeMulLeftRelativeInequalityAt : card X * card Λ ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hΛ).trans h2
  have hXC : card X * card C ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hC).trans h2
  have sqrtLogRelativeInequalityAt : ∀ x, ∑ κ, ∑ a, idealEqLog 𝒜.P.frameInProof.D (M κ x a) ≤ 2 ^ (𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.finsuppAntidiagIffDegree)) := fun x =>
    calc _ ≤ ∑ _κ : R → F, ∑ _a : X → Λ → 𝒜.W, (2 : ℝ) ^ (card X * card C * 𝒜.𝓕.finsuppAntidiagIffDegree) :=
          sum_le_sum fun κ _ => sum_le_sum fun a _ => hD ▸ prod_le_card_relative_inequality_at _ _ (op · · κ) (isIntegralRelativeInequalityAt · · κ) a
      _ = (card (R → F) * card (X → Λ → 𝒜.W) : ℕ) * 2 ^ (card X * card C * 𝒜.𝓕.finsuppAntidiagIffDegree) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ ≤ 2 ^ (card R + card X * card Λ * 𝒜.𝓕.lw) * 2 ^ (card X * card C * 𝒜.𝓕.finsuppAntidiagIffDegree) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_bound_relative_inequality_at 𝒜.𝓕) (by positivity)
      _ ≤ _ := by
          rw [← pow_add, mul_add, mul_add, mul_one]
          exact pow_le_pow_right₀ one_le_two
            (add_le_add (add_le_add h1 (Nat.mul_le_mul_right _ hCardEqMulLeMulLeftRelativeInequalityAt)) (Nat.mul_le_mul_right _ hXC))
  have hF' : 𝒜.P.frameInProof.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.k + 1) 𝒜.P.h := hF.intermediate_field_gt le_rfl (by omega) (by omega)
  refine ⟨_, hR.polynomial_identity_planar_tensor_families hF' M (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [hV, M, mul_assoc]) hep sqrtLogRelativeInequalityAt (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) hc) elimSymSignIdentityWittVectorCondition, C, inferInstance, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), hΛ, hC, fun v i => IdealMvPowerSeries.comp (one_mem_pow v i) Sum.inl,
    fun v j => IdealMvPowerSeries.comp (pow_bound_in_proof v j) Sum.inl, fun v j ω => 𝒜.𝓕.mono (Nat.le_succ _) (isIntegralRelativeInequalityAt ..),
    fun ω hω => hN _ hω.from_cols_gt, fun ω => hPowBoundRelativeInequalityAt _, fun ω x => ?_⟩
  simp only [M, mul_assoc]

lemma sum_identity_relative_inequality_at {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : subgroupEquivEval p = ∑ a, subgroupEquivEval fun b => p (a, b) := by
  simp only [sum_identity_cond_nonempty_of_card_le, Fintype.sum_prod_type]
lemma inl_identity_relative_inequality_at {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    subgroupEquivEval p = subgroupEquivEval (fun a => p (.inl a)) + subgroupEquivEval fun b => p (.inr b) := by simp only [sum_identity_cond_nonempty_of_card_le, Fintype.sum_sum_type]
lemma cand_le {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : subgroupEquivEval p ≤ subgroupEquivEval q :=
  dep_le_pow id fun a ha => ⟨a, h a ha, rfl⟩

lemma mv_polynomial_iff_valuation {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W] (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → SubmoduleAddMonoidAlgebraFrame) (T' : X × S → (U → W) → SubmoduleAddMonoidAlgebraFrame)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = adjoinEqTop (∀ u, w u = d))
    (G : (Y → U → W) → SubmoduleAddMonoidAlgebraFrame) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  rw [sum_equiv_equiv_gt, ← range_identity_tactic_sign_type (fun _ => d) _ hi]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fintype.prod_prod_type fun s => T' s (a s), ← mul_assoc, ← prod_identity,
    Fintype.prod_of_injective pl hi _ (fun s => if ∃ y, pl y = s then T' s (a s) else 1)
      (fun s hs => ite_eq_right hs) fun y => by rw [ite_eq_left ⟨y, rfl⟩, h1], ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun s _ => by split_ifs with h <;> simp [h, h2 s, funext_iff]
lemma sum_le_card_relative_inequality_at {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) → m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_of_injective pl hi _ _ (fun s => h2 _ _) fun _ => rfl]
  exact sum_le_sum fun y _ => h1 y

lemma MvPolynomialMvPolynomialIdentity.surjective_iff_valuation {S : Type} [Fintype S] (h : MvPolynomialMvPolynomialIdentity 𝒜 c N TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, MonoCondition 𝒜.Γ c' fun ω => pl ω (cand y) = y) :
    MvPolynomialMvPolynomialIdentity 𝒜 (card S + c + 2 * c' + 414) N TwoFamGenSymData V fun ω (a : X' → S × Λ → 𝒜.W) =>
      SubmoduleParSubalgebraMatrixBindData ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω => Function.LeftInverse.injective (hc ω)
  have k : ∀ m, m ≤ 𝒜.Γ.logHeightLeFinrankPreLam c → card S * m ≤ 𝒜.Γ.logHeightLeFinrankPreLam (card S + c + 2 * c' + 414) := fun m h =>
    (Nat.mul_le_mul_left _ h).trans ((monomial_le_k _).trans (pow_bound_le (by omega)))
  refine ⟨S × C, inferInstance, _, _, by simpa using k _ h1, by simpa using k _ h2,
    fun v i => ((h3 (cand (v, i.1)) i.2).computable_gt_is_saturated (ho (v, i.1)) id none).mono (by omega),
    fun v j => ((h4 (cand (v, j.1)) j.2).computable_gt_is_saturated (ho (v, j.1))
      (fun f (a : S × Λ → _) => f fun l => a (j.1, l)) 1).mono (by omega),
    fun v j κ => ?_, fun κ hκ => le_trans ?_ (h6Impl κ hκ), fun κ o => ?_, fun κ x => ?_⟩
  ·
    split_ifs
    exacts [ZeroRelativeInequalityAtSubmodule.comp (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) (h5 ..) _, 𝒜.𝓕.coeff_eq_support 1 (.inr rfl)]
  ·
    simp only [sum_identity_relative_inequality_at, ← sum_add_distrib]
    refine sum_le_card_relative_inequality_at _ (hi κ) _ _ (fun y => ?_) fun x s h => ?_
    · simp only [Prod.mk.eta, hc, ite_true]
      exact add_le_add le_rfl (cand_le fun j => mt fun e => by rw [e]; rfl)
    · simp [not_exists.1 h _]
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨((pl κ p.1).1, (pl κ p.1).2, p.2), by simpa [hc] using a, fun q hq => ?_⟩
    dsimp only at hq
    split_ifs at hq with e
    cases b (_, _) hq
    rw [e]
  ·
    have : Inhabited 𝒜.W := ⟨0⟩
    rw [h8Impl, mv_polynomial_iff_valuation 0 _ (hi κ) (fun v w => adjoinEqTop (∀ i, IsSaturatedImpl x (st v i κ) (w i)) * ∏ j, op v j κ w) (fun s w => adjoinEqTop (∀ i,
      IsSaturatedImpl x (if pl κ (cand s) = s then st (cand s) i κ else none) (w i)) * ∏ j, if pl κ (cand s) = s then
      op (cand s) j κ w else 1) (by simp [hc]) fun s h w => by simp [not_exists.1 h _, IsSaturatedImpl]]
    simp only [prod_mul_distrib, prod_identity, Fintype.prod_prod_type, Prod.forall, id, ite_apply, Pi.one_apply]

variable {Q valuationSubringEqualityGadgets FinrankCondition P : Type} [Fintype Q] [Fintype valuationSubringEqualityGadgets] [Fintype FinrankCondition] [Fintype P] {en : P → Bool → FinrankCondition} {c₁ c₂ : ℕ}
def RelativeInequalityAtFinrankCondition {𝓦 : ZeroRelativeInequalityAtSubmodule} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (FinrankCondition → Λ → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame)
    (g' : (FinrankCondition → Λ ⊕ U → 𝓦.W) → Prop) (lv : FinrankCondition → U → Prop) (op : FinrankCondition → C → (Λ ⊕ U → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  (∀ v c, 𝓦.RelativeInequalityAt _ (op v c)) ∧ ∑ v, (subgroupEquivEval (lv v) + subgroupEquivEval (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : FinrankCondition → U → 𝓦.W, (∏ v, adjoinEqTop (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * adjoinEqTop (g' fun v => Sum.elim (x v) (y v))
lemma MvPolynomialMvPolynomialIdentity.op_mv_polynomial_relative_inequality_at {U C' : Type} [Fintype U] [Fintype C'] (hU : SubringIsomorphic 𝒜.z c₂ U) (hC : SubringIsomorphic 𝒜.z c₂ C')
    (wittVectorGaussianRealDistConditionMono : Q → FinrankCondition → valuationSubringEqualityGadgets → X) (hvImpl : ∀ q v, (wittVectorGaussianRealDistConditionMono q v).Injective)
    {g : Q → valuationSubringEqualityGadgets → (R → F) → (FinrankCondition → Λ → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame} {g' : Q → valuationSubringEqualityGadgets → (R → F) → (FinrankCondition → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → valuationSubringEqualityGadgets → (R → F) → ℕ}
    {lv : Q → valuationSubringEqualityGadgets → (R → F) → FinrankCondition → U → Prop} {op' : Q → valuationSubringEqualityGadgets → (R → F) → FinrankCondition → C' → (Λ ⊕ U → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame}
    (one_mem_pow : ∀ q o v u, MonoCondition 𝒜.Γ c₁ (lv q o · v u)) (pow_bound_in_proof : ∀ q o v u, MonoCondition 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, RelativeInequalityAtFinrankCondition (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, TwoFamGenSymData ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : MvPolynomialMvPolynomialIdentity 𝒜 c N TwoFamGenSymData V fun ω a => SubmoduleParSubalgebraMatrixBindData ω a * ∏ q, ∏ o, g q o ω fun v => a (wittVectorGaussianRealDistConditionMono q v o)) :
    MvPolynomialMvPolynomialIdentity 𝒜 (c + card (Q × FinrankCondition) + c₁ + c₂ + 2) (N + N') TwoFamGenSymData V
      fun ω (a : X → Λ ⊕ (Q × FinrankCondition) × U → 𝒜.W) => SubmoduleParSubalgebraMatrixBindData ω (fun x l => a x (.inl l)) *
        adjoinEqTop (∀ q o, g' q o ω fun v l => a (wittVectorGaussianRealDistConditionMono q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := h
  let pl : (Q × valuationSubringEqualityGadgets) × FinrankCondition → X × Q × FinrankCondition := fun s => (wittVectorGaussianRealDistConditionMono s.1.1 s.2 s.1.2, s.1.1, s.2)
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ h
    obtain ⟨h, rfl, rfl⟩ : wittVectorGaussianRealDistConditionMono q v o = wittVectorGaussianRealDistConditionMono q' v' o' ∧ q = q' ∧ v = v' := by simpa [pl] using h
    rw [hvImpl _ _ h]
  have k : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.logHeightLeFinrankPreLam c → SubringIsomorphic 𝒜.z c₂ B →
      card (A ⊕ (Q × FinrankCondition) × B) ≤ 𝒜.Γ.logHeightLeFinrankPreLam (c + card (Q × FinrankCondition) + c₁ + c₂ + 2) := fun A B _ _ a b => by
    rw [Fintype.card_sum]
    exact (add_bound_is_saturated a (le_trans ((SubringIsomorphic.coeff_eq_support _).inl_mem_inr b) pow_bound_in_proof_is_saturated)).trans (pow_bound_le (by omega))
  obtain ⟨L, L1, L2⟩ : ∃ L : X × Q × FinrankCondition → (R → F) → (U → Prop) × (C' → (Λ ⊕ U → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame),
      (∀ s, L (pl s) = fun ω => (lv s.1.1 s.1.2 ω s.2, op' s.1.1 s.1.2 ω s.2)) ∧
      ∀ y, (¬ ∃ s, pl s = y) → L y = fun _ => (fun _ => False, fun _ => 1) :=
    ⟨Function.extend pl _ _, hi.extend_apply _ _, fun y => Function.extend_apply' _ _ _⟩
  have SubmoduleFinrankCondition : ∀ y, (∀ u, MonoCondition 𝒜.Γ c₁ fun ω => (L y ω).1 u) ∧ (∀ u, MonoCondition 𝒜.Γ c₁ fun ω => (L y ω).2 u) ∧
      ∀ ω u, 𝒜.RelativeInequalityAt _ ((L y ω).2 u) := fun y => by
    by_cases e : ∃ s, pl s = y
    · obtain ⟨s, rfl⟩ := e; rw [L1]; exact ⟨one_mem_pow _ _ _, pow_bound_in_proof _ _ _, fun ω => (hg ..).1 _⟩
    · rw [L2 y e]; exact ⟨fun _ => MonoCondition.const _, fun _ => MonoCondition.const _, fun _ _ => 𝒜.𝓕.coeff_eq_support 1 (.inr rfl)⟩
  refine ⟨C ⊕ (Q × FinrankCondition) × C', inferInstance, fun v => Sum.elim (st v) fun i ω =>
    if (L (v, i.1) ω).1 i.2 then some none else none, fun v => Sum.elim (fun j ω a => op v j ω fun l => a (.inl l))
    fun j ω a => (L (v, j.1) ω).2 j.2 fun l => a (l.map id (j.1, ·)), k _ _ h1 hU, k _ _ h2 hC, ?_, ?_, ?_,
    fun κ hκ => ?_, fun κ o => ?_, fun ω x => ?_⟩
  ·
    rintro v (i | i)
    exacts [(h3 ..).mono (by omega), (((SubmoduleFinrankCondition _).1 _).map fun p => if p then some none else none).option_equiv_left_eq_polynomial.mono (by omega)]
  ·
    rintro v (i | i)
    exacts [SubringAlgebraicNumbers.mono (IdealMvPowerSeries.map (h4 ..) fun f (a : _ ⊕ _ → _) => f fun l => a (.inl l)) (by omega),
      (((SubmoduleFinrankCondition _).2.1 _).map fun f (a : _ ⊕ _ → _) => f fun l => a (l.map id (i.1, ·))).option_equiv_left_eq_polynomial.mono (by omega)]
  ·
    rintro v (i | i) κ
    exacts [ZeroRelativeInequalityAtSubmodule.comp (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) (h5 ..) _, ZeroRelativeInequalityAtSubmodule.comp (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) ((SubmoduleFinrankCondition _).2.2 _ _) _]
  ·
    simp only [inl_identity_relative_inequality_at, sum_identity_relative_inequality_at (α := Q × FinrankCondition), Sum.elim_inl, Sum.elim_inr]
    rw [sum_congr rfl fun v _ => by rw [add_add_add_comm, ← sum_add_distrib], sum_add_distrib]
    refine add_le_add (le_trans (sum_le_sum fun v _ => add_le_add le_rfl
      (cand_le fun j => mt fun e => by rw [e]; rfl)) (h6Impl κ hκ)) (le_trans (sum_le_card_relative_inequality_at pl hi (fun s =>
      subgroupEquivEval (lv s.1.1 s.1.2 κ s.2) + subgroupEquivEval (op' s.1.1 s.1.2 κ s.2 · ≠ 1)) _ (fun y => ?_) fun x s h => ?_)
      (le_trans ?_ (hm κ hκ)))
    · simp only [Prod.mk.eta, L1]
      exact add_le_add (cand_le (by simp)) (cand_le fun j => mt fun e => by rw [e]; rfl)
    · simp [L2 _ h, funext_iff]
    · simp only [Fintype.sum_prod_type]
      exact sum_le_sum fun q _ => sum_le_sum fun o _ => (hg ..).2.1
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨(p.1, .inl p.2), a, ?_⟩
    rintro ⟨v, i | i⟩ hq
    · cases b (_, _) hq; rfl
    · simp at hq
  have e1 : ∀ G : (X → Λ ⊕ (Q × FinrankCondition) × U → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame,
      ∑ a, G a = ∑ a : X → Λ → 𝒜.W, ∑ y : X → _ → 𝒜.W, G fun x => Sum.elim (a x) (y x) := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
      fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
      fun a => by congr 1; ext x (l | l) <;> rfl
  rw [h8Impl, e1]
  refine sum_congr rfl fun a _ => ?_
  simp only [(hg _ _ _).2.2]
  rw [← Fintype.prod_prod_type' (fun (q : Q) (o : valuationSubringEqualityGadgets) => _), ← sum_identity_cond_false, ← sum_identity_tactic_sign_type]
  have : Inhabited 𝒜.W := ⟨0⟩
  have := mv_polynomial_iff_valuation 0 pl hi _ (fun s w => adjoinEqTop (∀ u, ¬ (L s ω).1 u → w u = 0) * ∏ j, (L s ω).2 j (Sum.elim (a s.1) w))
    (fun _ => rfl) (fun s h w => by simp [L2 s h])
    fun y => ∏ s : Q × valuationSubringEqualityGadgets, adjoinEqTop (g' s.1 s.2 ω fun v => Sum.elim (a (wittVectorGaussianRealDistConditionMono s.1 v s.2)) (y (s, v)))
  simp only [L1, Fintype.prod_prod_type (α₁ := Q × valuationSubringEqualityGadgets), ← prod_mul_distrib] at this
  rw [this, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e2 : ∀ v s, (fun l => Sum.elim (a v) (y v) (Sum.map id (s, ·) l)) = Sum.elim (a v) fun u => y v (s, u) :=
    fun v s => by ext (l | l) <;> rfl
  have e3Impl : ∀ (p : Prop) w, IsSaturatedImpl x (if p then some none else none) w ↔ (¬ p → w = 0) := fun p w => by
    by_cases p <;> simp [*, IsSaturatedImpl]
  simp only [Sum.forall, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e2, e3Impl, ← mul_identity_tactic_sign_type, prod_mul_distrib,
    Fintype.prod_prod_type (α₁ := Q × FinrankCondition), Prod.forall (α := Q × FinrankCondition), ← prod_identity (X := Q × FinrankCondition),
    Fintype.prod_prod_type (α₁ := Q) (α₂ := valuationSubringEqualityGadgets), ← prod_identity (X := Q), ← prod_identity (X := valuationSubringEqualityGadgets), pl]
  rw [prod_congr rfl fun q _ => prod_congr rfl fun o _ => congrArg (fun w => adjoinEqTop (g' q o ω w))
    (funext fun v => e2 (wittVectorGaussianRealDistConditionMono q v o) (q, v))]
  ring

lemma MvPolynomialMvPolynomialIdentity.op_mv_polynomial {U C' : Type} [Fintype U] [Fintype C'] (hU : SubringIsomorphic 𝒜.z c₂ U) (hC : SubringIsomorphic 𝒜.z c₂ C')
    (wittVectorGaussianRealDistConditionMono : Q → FinrankCondition → valuationSubringEqualityGadgets → X) (hvImpl : ∀ q v, (wittVectorGaussianRealDistConditionMono q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → valuationSubringEqualityGadgets → (R → F) → (FinrankCondition → Λ → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame} {ld : Q → valuationSubringEqualityGadgets → (R → F) → P → ℕ} {m : Q → valuationSubringEqualityGadgets → (R → F) → ℕ}
    {lv : Q → valuationSubringEqualityGadgets → (R → F) → FinrankCondition → U → Prop} {op' : Q → valuationSubringEqualityGadgets → (R → F) → FinrankCondition → C' → (Λ ⊕ U → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame}
    (one_mem_pow : ∀ q o v u, MonoCondition 𝒜.Γ c₁ (lv q o · v u)) (pow_bound_in_proof : ∀ q o v u, MonoCondition 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, RelativeInequalityAtElimCondition (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, TwoFamGenSymData ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : MvPolynomialMvPolynomialIdentity 𝒜 c N TwoFamGenSymData V fun ω a => SubmoduleParSubalgebraMatrixBindData ω a * ∏ q, ∏ o, g q o ω fun v => a (wittVectorGaussianRealDistConditionMono q v o)) :
    MvPolynomialMvPolynomialIdentity 𝒜 (c + card (Q × FinrankCondition) + c₁ + c₂ + 2) (N + N') TwoFamGenSymData V
      fun ω (a : X → Λ ⊕ (Q × FinrankCondition) × U → 𝒜.W) => SubmoduleParSubalgebraMatrixBindData ω (fun x l => a x (.inl l)) *
        adjoinEqTop (∀ q o, SubmoduleCompletion en (ld q o ω) fun v s => a (wittVectorGaussianRealDistConditionMono q v o) (.inr ((q, v), cl s))) :=
  MvPolynomialMvPolynomialIdentity.op_mv_polynomial_relative_inequality_at (g' := fun q o ω w => SubmoduleCompletion en (ld q o ω) fun v s => w v (.inr (cl s))) hU hC wittVectorGaussianRealDistConditionMono hvImpl one_mem_pow pow_bound_in_proof hg hm h

lemma MvPolynomialMvPolynomialIdentity.rw {T : Type} (wittVectorGaussianRealDistConditionMono : Q → FinrankCondition → valuationSubringEqualityGadgets → X) (hvImpl : ∀ q v, (wittVectorGaussianRealDistConditionMono q v).Injective)
    {ν : Q → valuationSubringEqualityGadgets → (R → F) → T} (hν : ∀ q o, MonoCondition 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (FinrankCondition → Λ → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      SubsemiringMvPolynomial (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, TwoFamGenSymData ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : MvPolynomialMvPolynomialIdentity 𝒜 c N TwoFamGenSymData V fun ω a => SubmoduleParSubalgebraMatrixBindData ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (wittVectorGaussianRealDistConditionMono q v o)) :
    MvPolynomialMvPolynomialIdentity 𝒜 (c + card (Q × FinrankCondition) + c₁ + card P + 5) (N + card FinrankCondition * N') TwoFamGenSymData V
      fun ω (a : X → Λ ⊕ (Q × FinrankCondition) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => SubmoduleParSubalgebraMatrixBindData ω (fun x l => a x (.inl l)) *
        adjoinEqTop (∀ q o, SubmoduleCompletion en (ld q (ν q o ω)) fun v s => a (wittVectorGaussianRealDistConditionMono q v o) (.inr ((q, v), .inl s))) := by
  choose lv op H using fun q n => show ∃ lv, ∃ op : FinrankCondition → Fin 𝒜.z → _, (∃ o ω, ν q o ω = n) →
      RelativeInequalityAtElimCondition (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) (U := P × Fin 𝒜.z ⊕ Fin 𝒜.z) (card FinrankCondition * m q n) en (ld q n) (g q n) Sum.inl lv op by
    by_cases hn : ∃ o ω, ν q o ω = n
    · obtain ⟨o, ω, rfl⟩ := hn
      obtain ⟨lv, op, h⟩ := (hg q o ω).2.2.matrix_ack_membership (hg q o ω).1 (hg q o ω).2.1
      exact ⟨lv, op, fun _ => h⟩
    · exact ⟨default, default, fun h => absurd h hn⟩
  exact MvPolynomialMvPolynomialIdentity.op_mv_polynomial (((SubringIsomorphic.coeff_eq_support P).inl_mem_inr SubringIsomorphic.fin).mpr_in_proof SubringIsomorphic.fin) (SubringIsomorphic.fin.mono (by omega)) wittVectorGaussianRealDistConditionMono hvImpl _
    (fun q o v u => (hν q o).map (lv q · v u)) (fun q o v u => (hν q o).map (op q · v u))
    (fun q o ω => H _ _ ⟨o, ω, rfl⟩)
    (fun ω hω => by simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)) h
end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
