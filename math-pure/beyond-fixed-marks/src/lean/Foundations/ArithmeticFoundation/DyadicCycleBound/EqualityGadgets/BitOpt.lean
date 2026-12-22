-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.FinInf
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.CardGt
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.GaussianRealDistConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable {𝒜 : SubmoduleFinAttributeCandData} {D IsSymmSubCondition X Λ R : Type} [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : IntermediateFieldFinInf D IsSymmSubCondition → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : IntermediateFieldFinInf D IsSymmSubCondition → X → (R → F) → ℕ} {V : (R → F) → (𝒜.submoduleSlotsIdle → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame}

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (TwoFamGenSymData D IsSymmSubCondition × X) × Fin z → Bool ⊕ Unit → R) (o : X) (ω : R → F) (g : TwoFamGenSymData D IsSymmSubCondition)
def submodule_card_power_estimates (j : Fin z) : DualNumber := fun b => ω (bit ((g, o), j) b)
def evalGtIdentity : SubmoduleOptSumUnivFive :=
  (injectiveInjective (n · · ω) o g, fun row => subgroupEquivEval (RowSubmoduleCondition row (toAffinePoint (injectiveInjective (n · · ω) o g)) fun j => encodeBoundMaskedFourVertexModel (submodule_card_power_estimates bit o ω g j)))
def inlUniformBounds : ℕ := subgroupEquivEval fun j : Fin z => j < toAffinePoint (injectiveInjective (n · · ω) o g) ∧ (encodeBoundMaskedFourVertexModel (submodule_card_power_estimates bit o ω g j)).isRight

variable {n} {Γ : RealDepData (Fin z) z}
lemma mono_condition_card (hn : ∀ k o, MonoCondition Γ c (n k o)) :
    MonoCondition Γ (card (TwoFamGenSymData D IsSymmSubCondition) * (14 * c + 1400 + 2) + (14 * c + 1400)) (evalGtIdentity n bit o) := by
  refine MonoCondition.product_submodules fun g => ?_
  have len : MonoCondition Γ _ fun ω => injectiveInjective (n · · ω) o g := (hn (toAffinePointSumLeIsNonarchimedean g) o).eval_eq_zero (hn (expIdentitySumLeIsNonarchimedean g) o)
  exact (len.eval_eq_zero (MonoCondition.product_submodules fun row => len.card_gt_equality_gadgets (fun t : Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < toAffinePoint s ∧ t.2 < elimRow row (encodeBoundMaskedFourVertexModel b)) (SubringIsomorphic.fin.inl_mem_inr (SubringIsomorphic.coeff_eq_support _)))).mono (by simp; omega)
end data

def submoduleBitOpt (π : D → Equiv.Perm X) (cl : IntermediateFieldFinInf D IsSymmSubCondition → Bool → Fin 𝒜.z → Λ) (n : IntermediateFieldFinInf D IsSymmSubCondition → X → (R → F) → ℕ)
    (bit : (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame)
    (ω : R → F) (a : X × FrameCondition D IsSymmSubCondition → Λ → 𝒜.W) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (SumMemSubmoduleFinInf π cl (n · · ω) a) * ∏ g, ∏ o, mulIdentityEqualityGadgets (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) ψ (toAffinePoint (injectiveInjective (n · · ω) o g))
    (ofNatCondFinInf cl g (injectiveInjective (n · · ω) o g)) (fun j => encodeBoundMaskedFourVertexModel (submodule_card_power_estimates bit o ω g j))
    (∀ j : Fin 𝒜.z, ActValidCondition (j < toAffinePoint (injectiveInjective (n · · ω) o g)) (submodule_card_power_estimates bit o ω g j)) fun v => a (injectiveInjectiveFinInf π g v o)

abbrev lab' {U : Type} (lab : R → Option (ℕ × Bool)) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim lab fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma power_series_expand {lab : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame} (ok : 𝒜.SubringLamCondition)
    (hk : 𝒜.k < 𝒜.km) (hψ : ∀ x, ConstVarSaturationData 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : DepSubmoduleSubgroupEquivDepData 𝒜.P 𝒜.k 𝒜.f lab V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × FrameCondition D IsSymmSubCondition) * 𝒜.Γ.logHeightLeFinrankPreLam c ≤ 𝒜.nb) (h3 : card ((TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : MvPolynomialMvPolynomialIdentity 𝒜 c N (ValuationCondition 𝒜.σ₁ lab) V fun ω (a : X × FrameCondition D IsSymmSubCondition → Λ → 𝒜.W) => adjoinEqTop (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (valuation_lt_one_gaussian_real_dist_condition_mono π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (valuation_lt_one_gaussian_real_dist_condition_mono π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', DepSubmoduleSubgroupEquivDepData 𝒜.P (𝒜.k + 1) 𝒜.f (lab' (U := (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) lab (𝒜.P.i₀ + 𝒜.k)) V' ∧
      MvPolynomialMvPolynomialIdentity (𝒜.next 1) c N (ValuationCondition 𝒜.σ₁ (lab' lab (𝒜.P.i₀ + 𝒜.k))) V'
        (submoduleBitOpt (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := MvPolynomialMvPolynomialIdentity.polynomial_identity_planar_tensor_families (U := (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => SumMemSubmoduleFinInf π cl (n · · κ) a) _
    (fun κ a u => matrixValid (ψ · (uniformMordellCountSharpEqRoot π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < toAffinePoint (injectiveInjective (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => submoduleValid (ψ · (uniformMordellCountSharpEqRoot π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < toAffinePoint (injectiveInjective (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => act_matrix (ok.1 ▸ hψ _)) (fun κ a u => matrix_eq_inl_valid) (fun κ a u b => submodule_eq_zero_valid) h1 h2 h3
    (h.congr fun κ a => by rw [prod_identity, mul_identity_tactic_sign_type]; exact (propext_exacts_eq (cond_iff_injective_injective (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [submoduleBitOpt, Fintype.prod_prod_type (α₁ := TwoFamGenSymData D IsSymmSubCondition × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (submodule_eq_mul_identity _).symm)

variable {bit : (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

lemma mono_condition_gt_submodule (A : IsCompactIsOpenCondition 𝒜.W) (o : X) (hμ : MonoCondition 𝒜.Γ c₁ (evalGtIdentity n bit o)) (g : TwoFamGenSymData D IsSymmSubCondition) (v : Fin 4) (j : Option (Fin 𝒜.z)) :
    MonoCondition 𝒜.Γ (19 * c₁ + 6000) fun ω => submoduleIsCompactIsOpenCondition (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) A (!opt (evalGtIdentity n bit o ω)) (toAffinePoint (injectiveInjective (n · · ω) o g))
      (ofNatCondFinInf cl g (injectiveInjective (n · · ω) o g)) (fun j => encodeBoundMaskedFourVertexModel (submodule_card_power_estimates bit o ω g j))
      (∀ j : Fin 𝒜.z, ActValidCondition (j < toAffinePoint (injectiveInjective (n · · ω) o g)) (submodule_card_power_estimates bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.card_gt_equality_gadgets (fun j => bit ((g, o), j)) (fun j s b => ¬ ActValidCondition (j < toAffinePoint (s g).1) b) SubringIsomorphic.fin).map
      fun m _ => adjoinEqTop (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have maximal_ideal_eq_log := MonoCondition.product_submodules fun i : Fin 8 => hμ.card_gt_equality_gadgets (fun t : Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < toAffinePoint (s g).1 ∧ t.2 < elimRow (!opt s) (encodeBoundMaskedFourVertexModel b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (SubringIsomorphic.fin.inl_mem_inr (SubringIsomorphic.coeff_eq_support _))
    refine ((((hμ.eval_eq_zero (MonoCondition.card_gt_mono_condition (bit ((g, o), j)))).eval_eq_zero maximal_ideal_eq_log).map fun s => submoduleBool (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) A (!opt s.1.1)
      (toAffinePoint (s.1.1 g).1) (ofNatCondFinInf cl g (s.1.1 g).1) v j (encodeBoundMaskedFourVertexModel s.1.2) s.2).mono (by simp; omega)).congr fun ω => ?_
    simp only [submoduleIsCompactIsOpenCondition, Option.elim, finrankLeMinpoly, ← dep_identity_cond_nonempty_of_card_le]; rfl

lemma mv_polynomial_gt_bit {A : IsCompactIsOpenCondition 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame} (hA : ∀ row s side, 𝒜.RelativeInequalityAt _ (A row s side))
    (hψ : ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ))
    (hμ : ∀ o, MonoCondition 𝒜.Γ c₁ (evalGtIdentity n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : MvPolynomialMvPolynomialIdentity 𝒜 c N G V (submoduleBitOpt π cl n bit ψ)) :
    MvPolynomialMvPolynomialIdentity 𝒜 (c + card (TwoFamGenSymData D IsSymmSubCondition × Fin 4) + (19 * c₁ + 6000) + 3 + 2) (N + (13 * B + 4 * card (TwoFamGenSymData D IsSymmSubCondition) * card X)) G V
      fun ω a => adjoinEqTop (InlInjectiveInjectiveCondition π cl (n · · ω) (evalGtIdentity n bit · ω) (fun o => opt (evalGtIdentity n bit o ω)) a) := by
  refine (MvPolynomialMvPolynomialIdentity.op_mv_polynomial_relative_inequality_at (SubmoduleParSubalgebraMatrixBindData := fun ω a => adjoinEqTop (SumMemSubmoduleFinInf π cl (n · · ω) a)) ((SubringIsomorphic.coeff_eq_support Bool).inl_mem_inr SubringIsomorphic.fin) ?_ (injectiveInjectiveFinInf π) (injective_injective_injective π)
    (fun g o v u => ?_) (fun g o => mono_condition_gt_submodule A o (hμ o) g)
    (fun g o ω => mul_identity_row (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) (hA _) (hψ _) ?_ _ _ _) (fun ω hω => ?_) h).congr fun ω a => (mul_identity_tactic_sign_type ..).symm
  · have := 𝒜.hz.out; simp [SubringIsomorphic]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => CondLenCondition (toAffinePoint (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := injective_injective_bound (n := (n · · ω)) o g; have := hn (toAffinePointSumLeIsNonarchimedean g) o ω; omega
  · have h1 : ∑ g, ∑ o, n (toAffinePointSumLeIsNonarchimedean g) o ω ≤ B := le_trans (by rw [sum_identity_fin_inf]; omega) (hB ω hω)
    have h2 : ∑ g, ∑ o, toAffinePoint (injectiveInjective (n · · ω) o g) * 4 ≤ ∑ g, ∑ o, n (toAffinePointSumLeIsNonarchimedean g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (injective_injective_bound (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith

lemma mono_condition_gt {μ : X → (R → F) → TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive} {op : X → (R → F) → Bool} (hn : ∀ k o, MonoCondition 𝒜.Γ c₁ (n k o))
    (hμ : ∀ o, MonoCondition 𝒜.Γ c₁ (μ o)) (ho : ∀ o, MonoCondition 𝒜.Γ c₁ (op o)) (q p o) :
    MonoCondition 𝒜.Γ (card (IsLeftIsRight D IsSymmSubCondition) * (c₁ + 2) + 3 * c₁ + 4) fun ω => valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((MonoCondition.product_submodules fun k : IsLeftIsRight D IsSymmSubCondition => hn k o).eval_eq_zero ((ho o).eval_eq_zero (ho (π k.1.1 o)))).mono (by omega)).map
      fun s => condInl cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).eval_eq_zero (ho o)).mono (by omega)).map fun s => condFinInf cl s.1 s.2 g p

lemma mv_polynomial_card {μ : X → (R → F) → TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive} {op : X → (R → F) → Bool} (ho : ∀ o, MonoCondition 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = injectiveInjective (n · · ω) o g)
    (h : MvPolynomialMvPolynomialIdentity 𝒜 c N G V fun ω a => adjoinEqTop (InlInjectiveInjectiveCondition π cl (n · · ω) (μ · ω) (op · ω) a)) :
    MvPolynomialMvPolynomialIdentity 𝒜 (card (FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) + c + 2 * c₁ + 414) N G V fun ω (a : X → SubringMvPolynomialFinInf D IsSymmSubCondition Λ 𝒜.z → 𝒜.W) =>
      adjoinEqTop (∀ q o p (j : Fin 𝒜.z), j < (valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (sumLeIsNonarchimedean π q (valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (sumLeIsNonarchimedean π q (valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.surjective_iff_valuation (fun ω x => subalgebraMatrixInl π (op x.1 ω) x) (fun y => ((degreeEqValuation π y.2.2)⁻¹ y.1, y.2.1)) (fun _ _ => by simp [subalgebraMatrixInl])
    fun y => (ho ((degreeEqValuation π y.2.2)⁻¹ y.1)).map fun s => subalgebraMatrixInl π s ((degreeEqValuation π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => propext_exacts_eq (iff_and_assoc_and_congr (hμ · ω) a)

section good
variable {U : Type} [Fintype U] {lab : R → Option (ℕ × Bool)} {i σ : ℕ} {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma valuation_condition_gt_inl (h : ValuationCondition σ (lab' lab i) ω) : ValuationCondition σ lab fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
lemma inr_bound_bit_opt (h : ValuationCondition σ (lab' lab i) ω) (b : Bool) : subgroupEquivEval (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, b))
end good

lemma inl_le_card {σ : ℕ} {ω : R → F} (h : ∀ b, subgroupEquivEval (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, inlUniformBounds n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have one : ∀ o g, inlUniformBounds n bit o ω g ≤ ∑ b, subgroupEquivEval fun j => ω (bit ((g, o), j) (.inl b)) = 1 := fun o g => by
    simp only [inlUniformBounds, sum_identity_cond_nonempty_of_card_le, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h0 h1 h2 <;> first | omega | exact absurd (inl_identity_valid h0.2) (by simp [submodule_card_power_estimates, *])
  have all : ∑ o, ∑ g, inlUniformBounds n bit o ω g ≤ 2 * σ := calc
    _ ≤ ∑ b, subgroupEquivEval fun u => ω (bit u (.inl b)) = 1 := by
      simp only [sum_identity_relative_inequality_at (α := TwoFamGenSymData D IsSymmSubCondition × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2 * σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * inlUniformBounds n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((cand_le fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith

lemma bit_le_card {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, subgroupEquivEval (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((valuationLePow π cl (n · · ω) (evalGtIdentity n bit · ω) (fun o => opt (evalGtIdentity n bit o ω)) q p o).valuationGrindPerm : ℝ)) ^ 2 / finInf q ≤
      (1 + δ) * (Ψ / 640 + card (TwoFamGenSymData D IsSymmSubCondition) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have node : ∀ o, ∑ q, (∑ p, ((valuationLePow π cl (n · · ω) (evalGtIdentity n bit · ω) (fun o => opt (evalGtIdentity n bit o ω)) q p o).valuationGrindPerm : ℝ)) ^ 2 /
      finInf q ≤ (1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (TwoFamGenSymData D IsSymmSubCondition)) +
        (1 + δ⁻¹) * ∑ g, (inlUniformBounds n bit o ω g : ℝ) ^ 2 := fun o => by
    have h1 := dim_le_card hδ (evalGtIdentity n bit o ω) (inlUniformBounds n bit o ω) fun g =>
      add_eq_is_right (c := toAffinePoint (injectiveInjective (n · · ω) o g))
        (by have := injective_injective_bound (n := (n · · ω)) o g; have := hn (toAffinePointSumLeIsNonarchimedean g) o; omega) _
    have h2 : 0 ≤ δ * ∑ k : IsLeftIsRight D IsSymmSubCondition, (n k o ω : ℝ) ^ 2 := by positivity
    rw [fin_inf_eq_dim, sum_identity_fin_inf]
    simp only [evalGtIdentity, injectiveInjective] at h1 ⊢
    linarith
  have mv_polynomial_le_finrank : ∑ o, ∑ g, (inlUniformBounds n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast inl_le_card h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X : ℝ)]
  gcongr

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
