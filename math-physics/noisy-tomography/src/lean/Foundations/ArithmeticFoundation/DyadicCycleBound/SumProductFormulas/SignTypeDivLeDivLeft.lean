-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.LowOrbitRangeActionData
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.EquivGt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

open LevelReduction

@[reducible] def Val.valToXSignType (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.mprInProof (V V' : Val) : Val := ⟨V.a + V'.a, V.matrixSumProductFormulas ⊕ V'.matrixSumProductFormulas, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.val_in_proof_sign_type_div_le_div_left (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.valToXSignType lo k φ).SrcCompatAevalIffTgtData j φ :=
  ⟨⟨j - lo, by omega⟩, .refl _, Nat.add_sub_cancel' h1, fun _ => rfl⟩
lemma Val.val_lo (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.valToXSignType lo k φ).SubringLamCondition D lo' hi :=
  fun t => ⟨h1.trans (Nat.le_add_right ..), (Nat.add_lt_add_left t.2 lo).trans_le h2, h⟩
lemma Val.inl_cast_add_emb : V.Le (V.mprInProof V') := fun t => ⟨.inl t, Fin.castAddEmb _, rfl, fun _ => rfl⟩
lemma Val.inr_nat_add_emb : V'.Le (V.mprInProof V') := fun t => ⟨.inr t, Fin.natAddEmb _, rfl, fun _ => rfl⟩
lemma Val.SrcCompatAevalIffTgtData.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.SrcCompatAevalIffTgtData j ψ) (h' : V.Le V') : V'.SrcCompatAevalIffTgtData j ψ := by
  obtain ⟨t, e, ht, hφ⟩ := h
  obtain ⟨t', e', ht', hφ'⟩ := h' t
  exact ⟨t', e.trans e', ht'.trans ht, fun v => (hφ' v).trans (hφ _)⟩
lemma Val.SubringLamCondition.mpr_in_proof (h : V.SubringLamCondition D lo hi) (h' : V'.SubringLamCondition D lo hi) : (V.mprInProof V').SubringLamCondition D lo hi := by
  rintro (t | t)
  · exact ⟨(h t).1, (h t).2.1, fun v => (h t).2.2 _⟩
  · exact ⟨(h' t).1, (h' t).2.1, fun v => (h' t).2.2 _⟩
lemma Val.SubringLamCondition.mono (h : V.SubringLamCondition D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.SubringLamCondition D' lo' hi' :=
  fun t => ⟨h1.trans (h t).1, (h t).2.1.trans_le h2, fun v => ((h t).2.2 v).trans (Int.ofNat_le.2 h0)⟩
lemma card_identity_sign_type_div_le_div_left : card (@MatrixOverCondition V) = 6561 + card V.matrixSumProductFormulas * (4 * 4 ^ V.a) := by
  have powIdentitySignTypeDivLeDivLeft : card SignType = 3 := rfl
  simp [powIdentitySignTypeDivLeDivLeft]
end

def signTypeSignTypeDivLeDivLeft (K C C' l : ℕ) : AddMonoidAlgebraData := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * logLeNatAbs (2 ^ l)⟩

def GenElimCondition (a e K n₀ : ℕ) : Prop := ∀ (vanishingIdealMvPolynomial : Val) (D₁ i₀ l I C C' n M γ cardFactorial : ℕ), vanishingIdealMvPolynomial.SubringLamCondition D₁ 0 i₀ → 1 ≤ I →
  vanishingIdealMvPolynomial.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@MatrixOverCondition vanishingIdealMvPolynomial) + a * I < 2 ^ cardFactorial →
  ∃ (V : Val) (E : (Lst (a * I + 1) M γ cardFactorial l (vanishingIdealMvPolynomial.a + a + 1) ⊕ LstCardFactorial (a * I + 1) M × BinaryVector l → F) → SubmoduleAddMonoidAlgebraFrame),
    V.SubringLamCondition D₁ 0 (i₀ + e * I) ∧ V.a = vanishingIdealMvPolynomial.a + K * n ∧ card V.matrixSumProductFormulas ≤ card vanishingIdealMvPolynomial.matrixSumProductFormulas + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, idealEqLog D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((vanishingIdealMvPolynomial.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * logLeNatAbs (2 ^ l)))) ∧
      CoeffSupportCondition 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@MatrixOverCondition vanishingIdealMvPolynomial) + a * I + cardFactorial ≤ q → vanishingIdealMvPolynomial.a + a + 1000 ≤ q → l ≤ q →
      @HasSubmoduleBound V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * logLeNatAbs (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (Pl : Type) [Fintype Pl] (P : FrameFrameNormData) (linearIndependentInProof : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ T' → (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.frameInProof.D → P.i₀ = i₀ → P.frameInProof.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * logLeNatAbs (2 ^ l)) + 3) + P.frameInProof.s ≤ P.h →
      (signTypeSignTypeDivLeDivLeft K C C' l).SignIdentityWittVectorCondition P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ linearIndependentInProof false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ linearIndependentInProof true * 2 ^ M →
      ∀ f : (BinaryVector T → Pl → F) → SubmoduleAddMonoidAlgebraFrame, @SubalgebraVal vanishingIdealMvPolynomial _ _ y f →
        LowOrbitRangeActionData P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + cardFactorial + (vanishingIdealMvPolynomial.a + a + 1) * (l + (a * I + 1))) (2 ^ M) linearIndependentInProof E
          fun x : Pl × BinaryVector T' → SubmoduleIdealMvPowerSeries l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma one_bound_sign_type_div_le_div_left (w : ℕ) : 1 ≤ logLeNatAbs w := Nat.one_le_pow _ _ (Nat.succ_pos _)

private def SignTypeValCondition {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.SrcCompatAevalIffTgtData j φ₁ → V.SrcCompatAevalIffTgtData j φ₂ →
        @RowSideCondition V D j (signTypeSignTypeDivLeDivLeft K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) ∧
          @SubmoduleConditionSideRow V D j (signTypeSignTypeDivLeDivLeft K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) _ _ _ _ _ fl β ld

private lemma add_le_d {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  refine (Nat.mul_le_mul_right n ?_).trans hD
  calc C + C' + b ≤ (1 + b) * (C + C') := by nlinarith [Nat.zero_le (b * C')]
    _ ≤ K * (C + C') := Nat.mul_le_mul_right _ hK

private lemma add_le_mul_sign_type_div_le_div_left {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C :=
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ K * C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hK

private lemma dist_bound_mul_le_mul_right {subalgebraSignTypeDivLeDivLeft β K C C' n l D j : ℕ} {φ} (h : ValConditionEqualityGadgets 4 subalgebraSignTypeDivLeDivLeft C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (subalgebraSignTypeDivLeDivLeft + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.SrcCompatAevalIffTgtData j φ) :
    @RowSideCondition V D j (signTypeSignTypeDivLeDivLeft K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) := by
  have dist_bound_mul_mem_of_real := h.2 V D j (2 ^ l) 4 hV (add_le_d hC (by omega) hD) hl
    ((Nat.mul_le_mul_right n (by omega)).trans hn) le_rfl
  have short : 2 ^ l ≤ 2 ^ l * logLeNatAbs (2 ^ l) := Nat.le_mul_of_pos_right _ (one_bound_sign_type_div_le_div_left _)
  refine (side_in_proof dist_bound_mul_mem_of_real).mono ?_ (Nat.div_le_div_left (by omega) (by omega)) ?_
    (Nat.div_le_div_left (by omega) (by omega)) ?_
  · calc 1000 * (subalgebraSignTypeDivLeDivLeft * 2 ^ l * logLeNatAbs (2 ^ l) + 2 ^ l) ≤ 1000 * (subalgebraSignTypeDivLeDivLeft * 2 ^ l * logLeNatAbs (2 ^ l) + 2 ^ l * logLeNatAbs (2 ^ l)) := by omega
      _ = 1000 * (subalgebraSignTypeDivLeDivLeft + 1) * 2 ^ l * logLeNatAbs (2 ^ l) := by ring
      _ ≤ K * 2 ^ l * logLeNatAbs (2 ^ l) := by gcongr
  · exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le (add_le_mul_sign_type_div_le_div_left hC (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma pow_gt_equiv {k d β ld mvPolynomialSignTypeDivLeDivLeft b K C C' n l D j : ℕ} {g : Fin d → BinaryVector k} {φ}
    (h : ValEquivCondition g β ld mvPolynomialSignTypeDivLeDivLeft C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < mvPolynomialSignTypeDivLeDivLeft) (h1 : mvPolynomialSignTypeDivLeDivLeft ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.SrcCompatAevalIffTgtData j φ) :
    @SubmoduleConditionSideRow V D j (signTypeSignTypeDivLeDivLeft K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have size : mvPolynomialSignTypeDivLeDivLeft * 2 ^ l * logLeNatAbs (2 ^ l) ≤ K * 2 ^ l * logLeNatAbs (2 ^ l) := by gcongr
  refine (h.2 V D j l hV (add_le_d hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)).mono size
    (Nat.div_le_div_left h1 h0) (Nat.mul_le_mul_right _ ?_) (Nat.div_le_div_left h1 h0) size
  simpa using add_le_mul_sign_type_div_le_div_left (c := 1) hC (by omega : 1 * (1 + b) ≤ K)

private lemma x_mem_c (h₁ : PermConditionSubmoduleSpanCondition) {k d β ld finrankEqProd b mvPolynomialSignTypeDivLeDivLeft : ℕ} {g : Fin d → BinaryVector k} (h0 : 0 < mvPolynomialSignTypeDivLeDivLeft)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → mvPolynomialSignTypeDivLeDivLeft * (C + b) ≤ C' → finrankEqProd * (C + C') ^ 3 ≤ n → ∃ φ, ValEquivCondition g β ld mvPolynomialSignTypeDivLeDivLeft C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ SignTypeValCondition (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨instValuationSubringMax, hSubalgebraSignTypeDivLeDivLeft, subalgebraSignTypeDivLeDivLeft, -, hq⟩ := imp_intermediate_field h₁ 4
  have hb : 1 + b ≤ mvPolynomialSignTypeDivLeDivLeft * (1 + b) := Nat.le_mul_of_pos_left _ h0
  obtain ⟨K, k1Impl, k2Impl, k3, k4⟩ : ∃ K, 160 * (1 + hSubalgebraSignTypeDivLeDivLeft) ≤ K ∧ 1000 * (subalgebraSignTypeDivLeDivLeft + 1) ≤ K ∧ mvPolynomialSignTypeDivLeDivLeft * (1 + b) ≤ K ∧ 16 + mvPolynomialSignTypeDivLeDivLeft ≤ K :=
    ⟨160 * (1 + hSubalgebraSignTypeDivLeDivLeft) + 1000 * (subalgebraSignTypeDivLeDivLeft + 1) + mvPolynomialSignTypeDivLeDivLeft * (1 + b) + (16 + mvPolynomialSignTypeDivLeDivLeft), by omega, by omega, by omega, by omega⟩
  refine ⟨K, instValuationSubringMax + finrankEqProd, by omega, fun D l C C' n hC hC' hn hl hK hD => ?_⟩
  rw [add_mul] at hn
  obtain ⟨φ₁, q⟩ := hq C C' n hC ((add_le_mul_sign_type_div_le_div_left hC k1Impl).trans hC') (by omega)
  obtain ⟨φ₂, r⟩ := hr C C' n hC ((add_le_mul_sign_type_div_le_div_left hC k3).trans hC') (by omega)
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  refine ⟨_, _, φ₁, φ₂, ?_, fun v => (q.1 v).trans (Int.ofNat_le.2 (add_le_d hC (by omega) hD)),
    fun v => (r.1 v).trans (Int.ofNat_le.2 (add_le_d hC (by omega) hD)), fun V j v₁ v₂ =>
    ⟨dist_bound_mul_le_mul_right q hC k1Impl k2Impl hl hK hD V v₁, pow_gt_equiv r hC h0 (by omega) (by omega) hl hK hD V v₂⟩⟩
  calc 8 * n + 8 + mvPolynomialSignTypeDivLeDivLeft * n ≤ (16 + mvPolynomialSignTypeDivLeDivLeft) * n := by rw [add_mul]; omega
    _ ≤ K * n := Nat.mul_le_mul_right _ k4

private lemma exists_val_card {vanishingIdealMvPolynomial : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : vanishingIdealMvPolynomial.SubringLamCondition D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.SubringLamCondition D 0 (i₀ + m) ∧ V.a = vanishingIdealMvPolynomial.a + A ∧ card V.matrixSumProductFormulas ≤ card vanishingIdealMvPolynomial.matrixSumProductFormulas + 2 * m ∧ vanishingIdealMvPolynomial.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.SrcCompatAevalIffTgtData j φ₁ ∧ V.SrcCompatAevalIffTgtData j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let new : Val := ((Val.valToXSignType i₀ m φ₁).mprInProof (Val.valToXSignType i₀ m φ₂)).mprInProof pad
  refine ⟨vanishingIdealMvPolynomial.mprInProof new, ?_, ?_, ?_, Val.inl_cast_add_emb, fun j l r => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (Nat.le_add_right ..)).mpr_in_proof
      (((Val.val_lo h₁ zero_le le_rfl).mpr_in_proof (Val.val_lo h₂ zero_le le_rfl)).mpr_in_proof fun t => t.elim)
  · show vanishingIdealMvPolynomial.a + (a₁ + a₂ + (A - (a₁ + a₂))) = vanishingIdealMvPolynomial.a + A
    omega
  · show card (vanishingIdealMvPolynomial.matrixSumProductFormulas ⊕ (Fin m ⊕ Fin m) ⊕ Empty) ≤ _
    simp [two_mul]
  · exact (((Val.val_in_proof_sign_type_div_le_div_left l r).mono Val.inl_cast_add_emb).mono Val.inl_cast_add_emb).mono Val.inr_nat_add_emb
  · exact (((Val.val_in_proof_sign_type_div_le_div_left l r).mono Val.inr_nat_add_emb).mono Val.inl_cast_add_emb).mono Val.inr_nat_add_emb

private lemma injective_ne_zero_sign_type_div_le_div_left {A : Type} [Fintype A] {cardFactorial : ℕ} (h : card A < 2 ^ cardFactorial) :
    ∃ cd : A → Fin cardFactorial → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨c, hc⟩ := value_eq_zero_power_estimates (A := A) (K := Fin cardFactorial) (by simpa using h)
  exact ⟨fun k => c (some k), c.injective.comp (Option.some_injective _),
    fun k e => Option.some_ne_none k (c.injective (e.trans hc.symm))⟩

private lemma card_factorial_hc {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : SignTypeValCondition fl β ld K n₀) (hc : Core a e fl β ld) : GenElimCondition a e K n₀ := by
  intro vanishingIdealMvPolynomial D i₀ l I C C' n M γ cardFactorial hV hI hα hC hC' hn hl hKn hD hγ hγ' hM hkbImpl
  obtain ⟨a₁, a₂, φ₁, φ₂, hA, b₁, b₂, hHCSignTypeDivLeDivLeft⟩ := hT D l C C' n hC hC' hn hl hKn hD
  obtain ⟨V, ok, arity, inl_gt_eq_to_x, le, hasImpl⟩ := exists_val_card (e * I) hV hA b₁ b₂
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  have d0_impl : 0 < D := (Nat.mul_pos (Nat.mul_pos hK (by omega)) n1).trans_le hD
  have hs : 2 ^ l ≤ K * 2 ^ l * logLeNatAbs (2 ^ l) :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (one_bound_sign_type_div_le_div_left _))
  obtain ⟨𝓜, kinds, args, maskInProof, measurableSetLeVolume⟩ := hc vanishingIdealMvPolynomial V D i₀ l _ I (signTypeSignTypeDivLeDivLeft K C C' l) d0_impl le hV hs hI hα
    fun j l r => hHCSignTypeDivLeDivLeft V j (hasImpl j l r).1 (hasImpl j l r).2
  obtain ⟨cd, inj, nz⟩ := injective_ne_zero_sign_type_div_le_div_left (kinds.trans_lt hkbImpl)
  have em : ∀ k, 𝓜.NumberFieldFinrankConditionVal k ↪ Fin (vanishingIdealMvPolynomial.a + a + 1) := fun k =>
    (Function.Embedding.nonempty_of_card_le (by simpa using (args k).trans (Nat.le_succ _))).some
  refine ⟨V, submoduleArgsOps em cd (a * I + 1) M γ, ok, arity, inl_gt_eq_to_x, submodule_eq_one_args_ops em cd nz, submodule_bound_args_ops em cd inj (fun k x => ?_) hM,
    fun q h1 h2 h3 h4 => submodule_in_proof_args_ops em cd maskInProof hM hγ h1 (by omega) h3 h4 ?_ hs, ?_⟩
  · exact ⟨HasSubmoduleBound.filter_le_b (maskInProof k) ok fun p => x p.1 p.2, HasSubmoduleBound.ep_impl (maskInProof k) ok fun p => x p.1 p.2⟩
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ hγ).trans h1)
  intro T' T y n₁ σ₁ ε Pl _ P linearIndependentInProof y1_impl hPl hn₁ hT' hσ polynomialSignTypeDivLeDivLeft hi flat log_bound completionIdentityGt linearIndependentHTSignTypeDivLeDivLeft gLeFinrank f hf
  refine card_factorial_linear_independent em inj nz (measurableSetLeVolume T' T y n₁ σ₁ ε Pl P y1_impl hPl hn₁ hT' hσ polynomialSignTypeDivLeDivLeft hi flat (le_trans ?_ log_bound) completionIdentityGt f hf)
    rfl hγ hγ' hM linearIndependentInProof (by simpa using linearIndependentHTSignTypeDivLeDivLeft) gLeFinrank
  have : 2 ^ l + 2 * (K * 2 ^ l * logLeNatAbs (2 ^ l)) + (signTypeSignTypeDivLeDivLeft K C C' l).m + 3 ≤ 4 * (K * 2 ^ l * logLeNatAbs (2 ^ l)) + 3 := by
    simp only [signTypeSignTypeDivLeDivLeft]; omega
  gcongr

theorem exists_log_card (h₁ : PermConditionSubmoduleSpanCondition) (h₂ : SubmoduleSpanConditionDyadicCycleApproximation) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ GenElimCondition a e K n₀ := by
  obtain ⟨K₀, submodule_eq_inl_gt⟩ := exists_unfold_add_mul h₂
  obtain ⟨ν, k₀, hEquivGt⟩ := s_mem_eval (inl_strict_bound equiv_gt) K₀
  obtain ⟨k, hk, d, g, β, ld, d0, hd, hValuePosLeMulOfPosLeft, hLdNonneg, finrankEqProd, b, mvPolynomialSignTypeDivLeDivLeft, hMvPolynomialSignTypeDivLeDivLeft, hr⟩ := submodule_eq_inl_gt ν k₀
  obtain ⟨a, e, a1, e1, hc⟩ := hEquivGt k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa using d0)
    (by simpa using hd) hValuePosLeMulOfPosLeft (by simpa using hLdNonneg)
  obtain ⟨K, n₀, K1, hT⟩ := x_mem_c h₁ hMvPolynomialSignTypeDivLeDivLeft hr
  exact ⟨a, e, K, n₀, a1, e1, K1, card_factorial_hc K1 hT hc⟩

end
end ArithmeticProofFramework.DyadicCycleBound
