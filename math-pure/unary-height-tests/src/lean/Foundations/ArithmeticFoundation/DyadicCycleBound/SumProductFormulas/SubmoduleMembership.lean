-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.EncodeBound

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

namespace CompUnusedVariablesTheorySubmoduleMembership
open LevelReduction

section vars
variable (Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition : Type)
abbrev ElimSubmoduleMembership := Q × R ⊕ Q × (Bool ⊕ submoduleSubmonoidEnd) ⊕ B × (Bool ⊕ submoduleSubmonoidEnd) ⊕ B × (R ⊕ X) ⊕ Q × labSubmoduleMembership × submoduleValuationCondition ⊕ B × Jb × submoduleValuationCondition
abbrev ElimInr := Q × X ⊕ ElimSubmoduleMembership Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition
variable {Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition}
def submoduleZModSubmoduleMembership (q : Q) : R ⊕ X → ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def elimInrSubmoduleMembership (q : Q) (t : Bool ⊕ submoduleSubmonoidEnd) : ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition := .inr (.inr (.inl (q, t)))
def elimInrBool (b : B) (t : Bool ⊕ submoduleSubmonoidEnd) : ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition := .inr (.inr (.inr (.inl (b, t))))
def elimInrSubmoduleSubmonoidEnd (b : B) (i : R ⊕ X) : ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition := .inr (.inr (.inr (.inr (.inl (b, i)))))
def elimInrSumProductFormulas (q : Q) (i : labSubmoduleMembership × submoduleValuationCondition) : ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def elimInrElim (b : B) (i : Jb × submoduleValuationCondition) : ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def fractionRingAlgebraMap {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : BinaryVector T → ι → F) (j : BinaryVector T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition N : Type} {T : ℕ}

def elimExtend (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma elim_extend_submodule_membership [Val] (e : R ↪ N) : (elimExtend (X := X) e).Injective := fun p p' h => by
  have h1 := (extend_iff e (fun r => p (.inl r)) fun r => p' (.inl r)).1 fun n => congrFun h (.inl n)
  funext i
  cases i with
  | inl r => exact h1 r
  | inr i => exact congrFun h (.inr i)
lemma elim_extend_gt [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    CompCondition fun z : ι → F => elimExtend e (fun i => z (v i)) n := by
  cases n with
  | inl n => exact extend_gt e (fun r => v (.inl r)) n
  | inr i => exact CompCondition.exists_arithmetic_abelian_heights _

def matrixAckMembership (e : R ↪ N) (z : ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition → F) :
    (Q ⊕ B) × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ N ⊕ X) ⊕ (Q × labSubmoduleMembership ⊕ B × Jb) × submoduleValuationCondition → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (elimInrSubmoduleMembership q t)) (elimExtend e fun i => z (submoduleZModSubmoduleMembership q i)) p.2)
      fun b => Sum.elim (fun t => z (elimInrBool b t)) (elimExtend e fun i => z (elimInrSubmoduleSubmonoidEnd b i)) p.2)
    fun p => p.1.elim (fun q => z (elimInrSumProductFormulas q.1 (q.2, p.2))) fun b => z (elimInrElim b.1 (b.2, p.2))
lemma elim_inr_submodule_membership [Val] (e : R ↪ N) (k) : CompCondition fun z : ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition → F => matrixAckMembership e z k := by
  rcases k with ⟨q | b, t | n⟩ | ⟨q | b, i⟩
  · exact CompCondition.exists_arithmetic_abelian_heights _
  · exact haveI : Nonempty (ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition) := ⟨elimInrSubmoduleMembership q (.inl true)⟩; elim_extend_gt e (submoduleZModSubmoduleMembership q) n
  · exact CompCondition.exists_arithmetic_abelian_heights _
  · exact haveI : Nonempty (ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition) := ⟨elimInrBool b (.inl true)⟩; elim_extend_gt e (elimInrSubmoduleSubmonoidEnd b) n
  · exact CompCondition.exists_arithmetic_abelian_heights _
  · exact CompCondition.exists_arithmetic_abelian_heights _

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype submoduleSubmonoidEnd] [Fintype labSubmoduleMembership] [Fintype Jb] [Fintype submoduleValuationCondition]

def submoduleSubmoduleMembership {labSubmoduleMembership : Type} [Fintype labSubmoduleMembership] (E : (submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) (w : labSubmoduleMembership × submoduleValuationCondition → F) : SubmoduleAddMonoidAlgebraFrame := ∏ j, E fun i => w (j, i)

lemma both_eq_elim_inr (e : R ↪ N) (E : (submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) (z : BinaryVector T → ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition → F) :
    both submoduleBoth (submodulePrImpl E) (fun g => matrixAckMembership e (z g)) =
      adjoinEqTop (ElimInlConditionInlGt (fractionRingAlgebraMap elimInrSubmoduleMembership z) (fractionRingAlgebraMap elimInrBool z) (fun j => elimExtend e (fractionRingAlgebraMap submoduleZModSubmoduleMembership z j)) fun j => elimExtend e (fractionRingAlgebraMap elimInrSubmoduleSubmonoidEnd z j)) *
        ((∏ j, submoduleSubmoduleMembership E (fractionRingAlgebraMap elimInrSumProductFormulas z j)) * ∏ j, submoduleSubmoduleMembership E (fractionRingAlgebraMap elimInrElim z j)) := by
  unfold both
  congr 1
  · let ε := (Equiv.prodSumDistrib (BinaryVector T) Q B).symm
    rw [submoduleBoth, inl_identity_exists_cont_continuous, iff_imp (I := fun _ : Unit => BinaryVector T × Q ⊕ BinaryVector T × B) (fun _ => ε) (fun _ => ε.injective)
      (fun j _ => ⟨(), ε.surjective j⟩) fun _ _ _ _ _ => rfl, Unique.forall_iff, ElimInlConditionInlGt]
    congr 2 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [submodulePrImpl, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def submoduleMembershipSumProductFormulas (cd : ℕ → submoduleSubmonoidEnd → F) (lab : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ labSubmoduleMembership × submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame)
    (R₁ : ((R ⊕ X) ⊕ Jb × submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) (z : BinaryVector T → ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (fun r => fractionRingAlgebraMap submoduleZModSubmoduleMembership z q (.inl r)) j ≤ σ) *
    inlGt cd R₀ R₁ (fun q => ¬ ValuationCondition σ₁ lab fun r => fractionRingAlgebraMap submoduleZModSubmoduleMembership z q (.inl r)) (fractionRingAlgebraMap submoduleZModSubmoduleMembership z) (fractionRingAlgebraMap elimInrSubmoduleMembership z) (fractionRingAlgebraMap elimInrBool z) (fractionRingAlgebraMap elimInrSubmoduleSubmonoidEnd z)
      (fractionRingAlgebraMap elimInrSumProductFormulas z) (fractionRingAlgebraMap elimInrElim z)

variable {cd : ℕ → submoduleSubmonoidEnd → F} {lab : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ labSubmoduleMembership × submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame}
  {R₁ : ((R ⊕ X) ⊕ Jb × submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame}

lemma submodule_membership_lab (h₀ : ∀ x, SignTypeExactsCondition (R₀ x)) (h₁ : ∀ x, SignTypeExactsCondition (R₁ x)) (z : BinaryVector T → ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition → F) :
    SignTypeExactsCondition (submoduleMembershipSumProductFormulas cd lab σ σ₁ R₀ R₁ z) :=
  (SignTypeExactsCondition.adjoin_eq_top _).mul ((SignTypeExactsCondition.adjoin_eq_top _).mul ((SignTypeExactsCondition.inl_mem_inr fun _ => (SignTypeExactsCondition.adjoin_eq_top _).mul ((SignTypeExactsCondition.adjoin_eq_top _).computable_gt_is_saturated (h₀ _))).mul
    (SignTypeExactsCondition.inl_mem_inr fun _ => (h₁ _).computable_gt_is_saturated (SignTypeExactsCondition.adjoin_eq_top _))))

lemma step_eq_iio_submodule_membership {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [elim_gt_sum_product_formulas, sum_equiv_equiv_gt]

theorem lab_gt_submodule_membership (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (BinaryVector T × B))
    (hcd : ∀ a < card (BinaryVector T × B), ∀ b < card (BinaryVector T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} (hE : E 0 = 1) {V : (R → F) → (X → F) → SubmoduleAddMonoidAlgebraFrame}
    (h₀ : ∀ κ, ValuationCondition σ₁ lab κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * submoduleSubmoduleMembership E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * submoduleSubmoduleMembership E w) (x : BinaryVector T → Q × X → F) :
    ∑ u : BinaryVector T → ElimSubmoduleMembership Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition → F, submoduleMembershipSumProductFormulas cd lab σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both submoduleBoth (submodulePrImpl E) (fun g => matrixAckMembership e (Sum.elim (x g) (u g))) =
      ∑ κ : BinaryVector T × Q → R → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have finsuppStrictBound : ∀ (labSubmoduleMembership : Type) [Fintype labSubmoduleMembership], submoduleSubmoduleMembership E (0 : labSubmoduleMembership × submoduleValuationCondition → F) = 1 := fun labSubmoduleMembership _ => prod_eq_one fun _ _ => hE
  simp only [both_eq_elim_inr, step_eq_iio_submodule_membership, sum_equiv_equiv_gt (X := BinaryVector T) (S := B) (Λ := Jb × submoduleValuationCondition)]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ u : BinaryVector T → _ → F, fractionRingAlgebraMap submoduleZModSubmoduleMembership (fun g => Sum.elim (x g) (Sum.elim (fun l => κ (g, l.1) l.2) (u g)) :
      BinaryVector T → ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition → F) = fun q => Sum.elim (κ q) fun i => x q.1 (q.2, i) := fun u => by
    funext q i
    cases i <;> rfl
  simp only [submoduleMembershipSumProductFormulas, hp, Sum.elim_inl, mul_assoc, ← mul_sum]
  by_cases hκ : ∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ
  swap
  · simp only [value_eq_zero_convex_hull_perimeters hκ, zero_mul]
  congr 1
  refine (inl_gt_eq_elim (dist_bound_le_n hl hσ hκ) hcd R₀ R₁ (finsuppStrictBound labSubmoduleMembership) (finsuppStrictBound Jb) (elim_extend_submodule_membership e) _).trans (prod_congr rfl fun q _ => ?_)
  split_ifs with a
  exacts [(h₀ _ a _).symm, (h₁ ..).symm]

theorem card_submodule_membership {w x s₀ s₁ : ℕ} (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : submoduleSubmonoidEnd ≃ Fin w)
    (h₀ : SubmoduleValCondition s₀ R₀) (h₁ : SubmoduleValCondition s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    ArgCondition (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (labSubmoduleMembership × submoduleValuationCondition) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (Jb × submoduleValuationCondition)))))) (x * T ^ 2)
      (submoduleMembershipSumProductFormulas (T := T) (Q := Q) (B := B) (encodeBoundMaskedFourVertexModel e) lab σ σ₁ R₀ R₁) := by
  have hw' : card submoduleSubmonoidEnd = T + T := by rw [Fintype.card_congr e, Fintype.card_fin, hw]
  have T5 : 100 * T ≤ T ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 100 ≤ T).trans (Nat.le_self_pow (by simp) T))
  have hx : (card Q + card B + 1) * (100 * T) ≤ x := (Nat.mul_le_mul_left _ T5).trans h3
  have hq : card Q + card B + 1 ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ (by omega)).trans (hx.trans h4)
  have p0 := Nat.two_pow_pos T
  have cbImpl : ∀ (I : Type) [Fintype I], card (BinaryVector T × I) = 2 ^ T * card I := fun I _ => by simp
  have c0 : SubmoduleValCondition (x * 2 ^ T) fun y : BinaryVector T × ((Q ⊕ B) × (Bool ⊕ submoduleSubmonoidEnd)) → F =>
      adjoinEqTop (ElimCondInlCondition (encodeBoundMaskedFourVertexModel e) (fun (j : BinaryVector T × Q) t => y (j.1, .inl j.2, t))
        fun (j : BinaryVector T × B) t => y (j.1, .inr j.2, t)) := by
    let := Val.aevalEqZeroSValid
    rcases isEmpty_or_nonempty (Q ⊕ B) with h | h
    · have : IsEmpty Q := ⟨fun q => h.elim (.inl q)⟩
      have : IsEmpty B := ⟨fun q => h.elim (.inr q)⟩
      exact submodule_in_proof_const one_gt fun y => one_identity_equivalence_loc ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    refine submodule_in_proof_arg_comp (elim_gt_setoid_membership e ?_ ?_ (fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) ?_
    · rw [cbImpl, hw, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) p0
    · rw [cbImpl, hw, pow_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [cbImpl, cbImpl, hw]
      calc _ ≤ 10 * (2 ^ T * (card Q + card B + 1)) * (10 * T) := by gcongr <;> [nlinarith; omega]
        _ = (card Q + card B + 1) * (100 * T) * 2 ^ T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hx
  have c1 := (StarCastGtCondition.sub_polynomial_matrix_congruence (I := Unit) hT (fun _ => c0) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, hw']
    nlinarith) h4).support_eq_algebra_map (κ := ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition) fun p => p.1.elim elimInrSubmoduleMembership elimInrBool p.2
  have c2 : HasSubmoduleBound (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (labSubmoduleMembership × submoduleValuationCondition) + 10 * s₀)))
      fun z : ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition → F => ∏ q, adjoinEqTop (z (elimInrSubmoduleMembership q (.inl true)) = 1 ↔
        ¬ ValuationCondition σ₁ lab fun r => z (submoduleZModSubmoduleMembership q (.inl r))) *
        submoduleRecInl R₀ (z (elimInrSubmoduleMembership q (.inl true))) (fun i => z (submoduleZModSubmoduleMembership q i)) fun i => z (elimInrSumProductFormulas q i) := submodule_gt_prod fun q => by
    have : Nonempty (ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition) := ⟨elimInrSubmoduleMembership q (.inl true)⟩
    have : card R ≤ card Q * card R := Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨q⟩)
    exact (submodule_gt_valuation_condition hl (by rw [pow_succ]; omega) (fun _ => CompCondition.exists_arithmetic_abelian_heights _) (CompCondition.exists_arithmetic_abelian_heights _)).mul
      (submodule_gt_encode_bound h₀ (CompCondition.exists_arithmetic_abelian_heights _) (fun _ => CompCondition.exists_arithmetic_abelian_heights _) fun _ => CompCondition.exists_arithmetic_abelian_heights _)
  have c3Impl : HasSubmoduleBound (card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (Jb × submoduleValuationCondition))))
      fun z : ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition → F => ∏ b,
        submoduleInlGt R₁ (z (elimInrBool b (.inl true))) (fun i => z (elimInrSubmoduleSubmonoidEnd b i)) fun i => z (elimInrElim b i) := submodule_gt_prod fun b => by
    have : Nonempty (ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition) := ⟨elimInrBool b (.inl true)⟩
    exact submodule_gt_comp_condition h₁ (CompCondition.exists_arithmetic_abelian_heights _) (fun _ => CompCondition.exists_arithmetic_abelian_heights _) fun _ => CompCondition.exists_arithmetic_abelian_heights _
  refine ((StarCastGtCondition.subring_linear_map (lab_gt_encode_bound (σ := σ) hl hR (κ := fun (z : ElimInr Q B R X submoduleSubmonoidEnd labSubmoduleMembership Jb submoduleValuationCondition → F) q r => z (submoduleZModSubmoduleMembership q (.inl r)))
    fun _ _ => CompCondition.exists_arithmetic_abelian_heights _)).mul (c1.mul (StarCastGtCondition.det_log (c2.mul c3Impl)))).mono le_rfl (by simp) fun _ z => ?_
  simp only [submoduleMembershipSumProductFormulas, inlGt, Fintype.prod_prod_type, prod_mul_distrib (s := (univ : Finset (BinaryVector T)))]
  rfl

end CompUnusedVariablesTheorySubmoduleMembership

open LevelReduction CompUnusedVariablesTheorySubmoduleMembership in
theorem submodule_frame_submodule_membership [Val] {P : FrameFrameNormData} {k σ₁ nR T submoduleMatrixIdentity x : ℕ} {minAnalyticAt sz : Bool → ℕ} {X submoduleValuationCondition Q R : Type} [Fintype X] [Fintype submoduleValuationCondition]
    [Fintype Q] [Fintype R] {E : (submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} {f : (X → F) → SubmoduleAddMonoidAlgebraFrame} {lab : R → Option (ℕ × Bool)}
    {V : (R → F) → (X → F) → SubmoduleAddMonoidAlgebraFrame} (hV : DepSubmoduleSubgroupEquivDepData P k f lab V) (hR : card R ≤ nR)
    (h : ∀ factorialBound, ∃ recInl : ((R ⊕ X) ⊕ Fin (minAnalyticAt factorialBound) × submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame, SubmoduleValCondition (sz factorialBound) recInl ∧ (∀ x, SignTypeExactsCondition (recInl x)) ∧
      ∀ κ, factorialBound = true ∨ ValuationCondition σ₁ lab κ → ∀ x,
        V κ x = ∑ w, recInl (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (submoduleMatrixIdentity * 2 ^ T))
    (h3 : (card Q + submoduleMatrixIdentity + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    SubmoduleOwnBoth P.frameInProof P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + minAnalyticAt false * card submoduleValuationCondition + nR + (k + 1) * T) +
            submoduleMatrixIdentity * (sz true + minAnalyticAt true * card submoduleValuationCondition + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + minAnalyticAt false * card submoduleValuationCondition + 3 * T) + submoduleMatrixIdentity * (nR + card X + minAnalyticAt true * card submoduleValuationCondition + 3 * T)⟩
      (submodulePrImpl (T := T) (J := Q) f) (both (submoduleBoth (J := Q ⊕ Fin submoduleMatrixIdentity) (submoduleSubmonoidEnd := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (submodulePrImpl (J := Q × Fin (minAnalyticAt false) ⊕ Fin submoduleMatrixIdentity × Fin (minAnalyticAt true)) E)) := by
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left submoduleMatrixIdentity hR
  have cbImpl : card (BinaryVector T × Fin submoduleMatrixIdentity) = submoduleMatrixIdentity * 2 ^ T := by simp [mul_comm]
  have hW : submoduleMatrixIdentity ≤ 2 ^ T := by
    have : 0 < T ^ 5 := Nat.pow_pos (by omega)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  refine ⟨ElimSubmoduleMembership Q (Fin submoduleMatrixIdentity) R X (Fin T ⊕ Fin T) (Fin (minAnalyticAt false)) (Fin (minAnalyticAt true)) submoduleValuationCondition, inferInstance,
    submoduleMembershipSumProductFormulas (encodeBoundMaskedFourVertexModel finSumFinEquiv) lab P.σ σ₁ R₀ R₁, matrixAckMembership e, ?_,
    (card_submodule_membership hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl fun _ _ => rfl,
    fun z => ⟨by simpa using (submodule_membership_lab s₀ s₁ z).filter_le_b, (submodule_membership_lab s₀ s₁ z).ep_impl⟩, elim_inr_submodule_membership e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T), Nat.mul_le_mul_left submoduleMatrixIdentity (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      have : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c, 2 * k * (T + 1) ^ 2 = d,
      minAnalyticAt false * card submoduleValuationCondition = u, minAnalyticAt true * card submoduleValuationCondition = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm submoduleMatrixIdentity, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := BinaryVector T × Q) (by simpa [mul_comm] using h1)
      (fun (_ : BinaryVector T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => SignTypeExactsCondition.ack_membership.ep_impl) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [submodulePrImpl, Fintype.prod_prod_type]
    · rw [lab_gt_submodule_membership hV.1 (cbImpl ▸ h2) (injective_encode_bound _ ?_) e h0 (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      · simp
      · rw [cbImpl, pow_add]
        exact Nat.mul_le_mul_right _ hW

end
end ArithmeticProofFramework.DyadicCycleBound
