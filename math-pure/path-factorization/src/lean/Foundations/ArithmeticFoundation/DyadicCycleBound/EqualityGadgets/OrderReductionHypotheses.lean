-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.RelativeInequalityAt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

variable {X valuationSubringEqualityGadgets : Type} [Fintype X] [Fintype valuationSubringEqualityGadgets]

def GaussianRealDistCondition {D : Type} [Fintype D] (𝒜 : SubmoduleFinAttributeCandData) (c nR N : ℕ) (en : D → Bool → valuationSubringEqualityGadgets → X) (K : ℕ) (Ψ : ℝ) : Prop :=
  ∃ (R Λ : Type) (_ : Fintype R) (_ : Fintype Λ) (cl : D → Bool → Fin 𝒜.z → Λ)
    (n : D → valuationSubringEqualityGadgets → (R → F) → ℕ) (lab : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.submoduleSlotsIdle → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame), card R ≤ nR ∧
    DepSubmoduleSubgroupEquivDepData 𝒜.P 𝒜.k 𝒜.f lab V ∧
    MvPolynomialMvPolynomialIdentity 𝒜 c N (ValuationCondition 𝒜.σ₁ lab) V (fun ω (a : X → Λ → 𝒜.W) => adjoinEqTop (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (en k false o) (cl k false j) = a (en k true o) (cl k true j))) ∧
    (∀ k o, MonoCondition 𝒜.Γ c (n k o)) ∧ (∀ k o ω, n k o ω ≤ K) ∧
    ∀ ω, ValuationCondition 𝒜.σ₁ lab ω → ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ
def SubmoduleOrderReductionHypotheses (𝒜 : SubmoduleFinAttributeCandData) (c : ℕ) (D : Type) [Fintype D] (nR N K oneLeMulOfOneLeOfOneLe s : ℕ) (toExtInProof Φ : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (π : D → Equiv.Perm X) (Ψ : ℝ),
    card X ≤ toExtInProof ∧ SubmoduleFinrankBoundConditionDualNumberFilterCondition oneLeMulOfOneLeOfOneLe s π ∧ GaussianRealDistCondition 𝒜 c nR N (valuation_lt_one_gaussian_real_dist_condition_mono π) K Ψ ∧ card X * card D * Ψ ≤ Φ

def condSide (row side b : Bool) : Fin 4 :=
  cond side (cond b 2 (cond row 1 3)) (cond b 0 (cond row 3 1))
def elimRow (row : Bool) (s : Bool ⊕ Bool) : ℕ := s.elim (fun hi => if row = hi then cond row 7 3 else 8) fun _ => 8
abbrev IsCompactIsOpenCondition (W : Type) := ∀ (row : Bool) (s : Bool ⊕ Bool), Bool → (Bool × Fin 4 ⊕ Fin (elimRow row s) → W) → SubmoduleAddMonoidAlgebraFrame
def SubmoduleElimConditionOrderReductionHypotheses {W : Type} [Fintype W] (D j : ℕ) (p : AddMonoidAlgebraData) (A : IsCompactIsOpenCondition W) : Prop :=
  ∃ ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → W) → SubmoduleAddMonoidAlgebraFrame,
    (∀ x, ConstVarSaturationData D j p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x) ∧
    ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ)
def SubmoduleZModIdentity (𝓕 : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt) (p : AddMonoidAlgebraData) (j : ℕ) : Prop :=
  ∃ A : IsCompactIsOpenCondition 𝓕.W, SubmoduleElimConditionOrderReductionHypotheses 𝓕.D j p A ∧ ∀ row s side, 𝓕.RelativeInequalityAt (j + 1) _ (A row s side)

def elimCardOrderReductionHypotheses (h β ld : ℕ) (s : ThreeSymbols) : ℕ := s.elim (ld + 1) fun _ => 2 * β * h
abbrev LogHeightCondition (W H G : Type) [Fintype H] (β ld : ℕ) :=
  ∀ s : ThreeSymbols, H → (Bool × Fin β ⊕ (Bool × G) × Fin (elimCardOrderReductionHypotheses (card H) β ld s) → W) → SubmoduleAddMonoidAlgebraFrame
def ElimCardCardCondition {W H G : Type} [Fintype W] [Fintype H] [Fintype G] (D j : ℕ) (p : AddMonoidAlgebraData) (fl : G → Equiv.Perm H) {β ld : ℕ}
    (π : H → H) (A : LogHeightCondition W H G β ld) : Prop :=
  ∀ x : H → Bool × Fin β → W, ConstVarSaturationData D j p (∀ v t, x v (true, t) = x (π v) (false, t)) fun s =>
    ∑ θ : H × G → Fin (elimCardOrderReductionHypotheses (card H) β ld s) → W, ∏ v, A s v (Sum.elim (x v) fun q =>
      θ (cond q.1.1 ((fl q.1.2)⁻¹ v) v, q.1.2) q.2)
def RelativeInequalityAtEquivCondition (𝓕 : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt) (p : AddMonoidAlgebraData) (j : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop := ∀ q : H, ∃ A : LogHeightCondition 𝓕.W H G β ld, ElimCardCardCondition 𝓕.D j p fl (· + q) A ∧ ∀ s v, 𝓕.RelativeInequalityAt (j + 1) _ (A s v)
def condInProof {H G : Type} (fl : G → Equiv.Perm H) (p : H × G) (b : Bool) : H := cond b (fl p.2 p.1) p.1

def SubmoduleResidueField {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] (f₁ : G₁ → Equiv.Perm H) (d β ld lam : ℕ) : Prop :=
  ∃ c, ∀ (J : Type) [Fintype J] (a b : J → H), ∃ (r : ℕ) (n : H × G₁ → ℕ), r ≤ c * (card J + 1) ∧
    (∀ p, n p ≤ c * (card J + 1)) ∧ card G₁ * ∑ u, ∑ g, n (u, g) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2))
      ≤ lam * (∑ u, subgroupEquivEval (a · = u) ^ 2 + ∑ u, subgroupEquivEval (b · = u) ^ 2) + c ∧
    ∀ (𝓦 : ZeroRelativeInequalityAtSubmodule) (Λ : Type) (cl hContinuousEqContinuousOfFinite : J → Λ), ∃ g : (H → Λ ⊕ (Fin r × H) × Bool × Fin β → 𝓦.W) → SubmoduleAddMonoidAlgebraFrame,
      SubsemiringMvPolynomial (c * (card J + 1)) (condInProof f₁) n g ∧ ∀ x : H → Λ → 𝓦.W, adjoinEqTop (∀ j, x (a j) (cl j) = x (b j) (hContinuousEqContinuousOfFinite j)) =
        ∑ y : H → (Fin r × H) × Bool × Fin β → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Fin r × H, adjoinEqTop (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t))
def LamEquivCondition : Prop := ∀ C, ∃ lam, ∀ (k a d β ld : ℕ), k ≤ a * a → 0 < β → ld * d ≤ C * β →
  ∃ f₁ : Fin (2 * 4 ^ a) → Equiv.Perm (BinaryVector k), SubmoduleResidueField f₁ d β ld lam

def SubmoduleFinAttributeCandData.OrderReductionHypotheses (𝒜 : SubmoduleFinAttributeCandData) (hyp : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt → AddMonoidAlgebraData → ℕ → Prop) : Prop :=
  ∀ j, 𝒜.P.i₀ ≤ j → j < 𝒜.P.i₀ + 𝒜.km → hyp 𝒜.𝓕 𝒜.p j
def SubgroupEquivSubmoduleCondition (hyp : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt → AddMonoidAlgebraData → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ) : Prop :=
  ∀ c, ∃ c' f, ∀ (𝒜 : SubmoduleFinAttributeCandData) nR N K oneLeMulOfOneLeOfOneLe s (B : ℕ) (toExtInProof Φ : ℝ), 𝒜.SubringLamCondition → 𝒜.OrderReductionHypotheses hyp → 𝒜.k + e ≤ 𝒜.km →
    c' * (K + 1) < 𝒜.z → c' * oneLeMulOfOneLeOfOneLe < 2 ^ s → toExtInProof ≤ B → Φ ≤ B ^ 2 → nR + c' * B * 𝒜.z ≤ 𝒜.nb →
    c' * B * 𝒜.Γ.logHeightLeFinrankPreLam c' ≤ 𝒜.nb → (c' * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ toExtInProof → SubmoduleOrderReductionHypotheses 𝒜 c D nR N K oneLeMulOfOneLeOfOneLe (s + f) toExtInProof Φ →
    SubmoduleOrderReductionHypotheses (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * oneLeMulOfOneLeOfOneLe) s (w * toExtInProof) (l * Φ + c' * toExtInProof ^ 2)
def InjInjectivePadicValNatData (hyp : ZeroRelativeInequalityAtSubmoduleRelativeInequalityAt → AddMonoidAlgebraData → ℕ → Prop) (D : Type) [Fintype D] (C f e : ℕ) : Prop :=
  ∀ I (𝒜 : SubmoduleFinAttributeCandData) (nR N K oneLeMulOfOneLeOfOneLe s B : ℕ), 𝒜.SubringLamCondition → 𝒜.OrderReductionHypotheses hyp → 𝒜.k + e * I ≤ 𝒜.km → C ^ I * (K + 2) ≤ 𝒜.z →
    C ^ I * oneLeMulOfOneLeOfOneLe < 2 ^ s → nR + C * I * B * 𝒜.z ≤ 𝒜.nb → C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb →
    C * 2 ^ I * (𝒜.z * 𝒜.σ₁) ≤ B → SubmoduleOrderReductionHypotheses 𝒜 0 D nR N K oneLeMulOfOneLeOfOneLe (s + f * I) B (B ^ 2) →
    ∃ Γ : RealDepData (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      SubmoduleOrderReductionHypotheses { 𝒜.next (e * I) with Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * oneLeMulOfOneLeOfOneLe) s
        (B / 2 ^ I) ((C * B / 2 ^ I) ^ 2)
def EquivPermConditionOrderReductionHypotheses : Prop := ∀ C, ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (BinaryVector k))
  (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
  ∃ (D : Type) (_ : Fintype D) (c f e : ℕ), 4 ≤ card D ∧
    InjInjectivePadicValNatData (fun 𝓕 p j => SubmoduleZModIdentity 𝓕 p j ∧ RelativeInequalityAtEquivCondition 𝓕 p j fl β ld) D c f e

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
