-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CenterInvariant

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

namespace MatrixSubmoduleSrcData
variable (𝓛 : MatrixSubmoduleSrcData)

def differentialEqAevalAeval (A B : 𝓛.SubringMvPolynomial) (t : Fin (𝓛.H + 2)) : 𝓛.SubringMvPolynomial := fun g p => if p.1.1.val < t.val then B g p else A g p

lemma iff_exists_succ_above_eq_succ_above (c : Fin (𝓛.H + 1)) (s s' : 𝓛.SubringMvPolynomial) :
    (𝓛.toFunSuccAbove c s).2 = (𝓛.toFunSuccAbove c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g p
    exact h g ((c.succAbove p.1, p.2.1), p.2.2) (c.succAbove_ne p.1)

lemma last_iff (A B : 𝓛.SubringMvPolynomial) (sg : Fin (𝓛.H + 2) → 𝓛.SubringMvPolynomial) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2) ↔ sg = 𝓛.differentialEqAevalAeval A B := by
  simp only [iff_exists_succ_above_eq_succ_above]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext t g p
    unfold differentialEqAevalAeval
    split_ifs with ht
    · induction t using Fin.reverseInduction with
      | last => rfl
      | cast t ih => exact (h t g p (Fin.ne_of_lt ht)).trans (ih (Nat.lt_succ_of_lt ht))
    · induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        exact (h t g p (Fin.ne_of_gt (not_lt.1 ht))).symm.trans (ih fun o => ht (Nat.lt_succ_of_lt o))
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c g p hp => ?_⟩
    · funext g p; simp [differentialEqAevalAeval]
    · funext g p; simp [differentialEqAevalAeval, p.1.1.2]
    · have hNeInProof := Fin.val_ne_of_ne hp
      simp only [differentialEqAevalAeval, Fin.val_succ, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl

lemma cast_succ_identity_differential_eq_aeval_aeval (A B : 𝓛.SubringMvPolynomial) (c : Fin (𝓛.H + 1)) :
    (𝓛.toFunSuccAbove c (𝓛.differentialEqAevalAeval A B c.castSucc)).1 = (𝓛.toFunSuccAbove c A).1 := by
  funext g p; simp [toFunSuccAbove, differentialEqAevalAeval]

lemma succ_identity_differential_eq_aeval_aeval (A B : 𝓛.SubringMvPolynomial) (c : Fin (𝓛.H + 1)) :
    (𝓛.toFunSuccAbove c (𝓛.differentialEqAevalAeval A B c.succ)).1 = (𝓛.toFunSuccAbove c B).1 := by
  funext g p; simp [toFunSuccAbove, differentialEqAevalAeval]

lemma last_eq_prod (A B : 𝓛.SubringMvPolynomial) (G : Fin (𝓛.H + 1) → 𝓛.SubalgebraMatrixSubmodule → 𝓛.SubalgebraMatrixSubmodule → SubmoduleAddMonoidAlgebraFrame) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.SubringMvPolynomial, adjoinEqTop (sg 0 = A) * adjoinEqTop (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.toFunSuccAbove c (sg c.castSucc)).1 (𝓛.toFunSuccAbove c (sg c.succ)).1 *
        adjoinEqTop ((𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2) =
      ∏ c, G c (𝓛.toFunSuccAbove c A).1 (𝓛.toFunSuccAbove c B).1 := by
  have key : ∀ sg : Fin (𝓛.H + 2) → 𝓛.SubringMvPolynomial, adjoinEqTop (sg 0 = A) * adjoinEqTop (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.toFunSuccAbove c (sg c.castSucc)).1 (𝓛.toFunSuccAbove c (sg c.succ)).1 *
        adjoinEqTop ((𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2) =
      adjoinEqTop (sg = 𝓛.differentialEqAevalAeval A B) *
        ∏ c : Fin (𝓛.H + 1), G c (𝓛.toFunSuccAbove c (sg c.castSucc)).1 (𝓛.toFunSuccAbove c (sg c.succ)).1 := fun sg => by
    rw [prod_mul_distrib, prod_identity, mul_identity_tactic_sign_type, mul_comm (∏ c, _), ← mul_assoc, mul_identity_tactic_sign_type,
      propext_exacts_eq (𝓛.last_iff A B sg)]
  rw [sum_congr rfl fun sg _ => key sg, sum_identity_bool]
  simp only [cast_succ_identity_differential_eq_aeval_aeval, succ_identity_differential_eq_aeval_aeval]
end MatrixSubmoduleSrcData

end
end ArithmeticProofFramework.DyadicCycleBound
