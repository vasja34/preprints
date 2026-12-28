-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.IteFalseRify

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)

noncomputable section
variable [Val]

abbrev DualNumber (J : Type) (x : ℕ) := J ⊕ IntermediateFieldFinInf x × J × Bool
abbrev SubmoduleMatrixInlInr (J : Type) (x w : ℕ) := J × (MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w) ⊕ Bool × DualNumber J x
abbrev SubmoduleMatrixMatchingTransfer (J T : Type) (x w : ℕ) := IntermediateFieldFinInf x × SubmoduleExistsNumberFieldMvPolynomial J T x w ⊕ Bool × DualNumber J x
abbrev AddSubgroupInlInr (J submoduleSubmonoidEnd T : Type) (x w : ℕ) := (CutOutInWeightElim J submoduleSubmonoidEnd x w ⊕ SubmoduleMatrixInlInr J x w) ⊕ SubmoduleMatrixMatchingTransfer J T x w
abbrev IdealInlInr (J : Type) (x : ℕ) := Option (DEqAdd x) × J ⊕ IntermediateFieldFinInf x × J × InlTransfer (x + 1)
abbrev MatrixCenterInvariant (J submoduleSubmonoidEnd : Type) (x : ℕ) :=
  (J × (Bool ⊕ submoduleSubmonoidEnd) ⊕ J × IntermediateFieldMatrix x) ⊕ IntermediateFieldFinInf x × J × InlTransfer (x + 1) ⊕ Bool × DualNumber J x ⊕ Bool × DualNumber J x

variable {x w D i s u m : ℕ} {p : AddMonoidAlgebraData} {J submoduleSubmonoidEnd T T' : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T] [Fintype T']
  (A : MatrixAddSubgroup x w) (IsOpenIsConnectedCondition : AddSubgroupSubmodule J submoduleSubmonoidEnd T x w) (etaleLam : submoduleSubmonoidEnd ↪ T) (em : IntermediateFieldMatrix x ↪ Fin w) (e : (Option (DEqAdd x) ⊕ IntermediateFieldFinInf x) ⊕ T ↪ T')

def filterIdentityInlInr (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (m : J → IntermediateFieldMatrix x → F) (q : Bool × DualNumber J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def existsNumberFieldInlInr (Y : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F) (q : Bool × DualNumber J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def submoduleInlInr (z : CutOutInWeightElim J submoduleSubmonoidEnd x w → F) (a : SubmoduleMatrixInlInr J x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop ((fun q => a (.inr q)) = filterIdentityInlInr (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def hcoordEachInl (z : CutOutInWeightElim J submoduleSubmonoidEnd x w → F) (a : SubmoduleMatrixInlInr J x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  submoduleInlInr z a * hcoordEach A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def pImpl (z : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop ((fun q => z (.inr (.inr q))) = existsNumberFieldInlInr fun κ k => z (.inr (.inl (κ, k)))) *
    (submoduleInlInr (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      injInjectiveCatData A IsOpenIsConnectedCondition (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def elimEtaleLam (z : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F) (q : IdealInlInr J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => finiteDimensionalNeIsIntegral etaleLam em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def rangeInclusion (z : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F) : IdealInlInr J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  toRingHomEqFinrank e (Sum.map Prod.fst Prod.fst) (elimEtaleLam etaleLam em z)
def matrixAddSubgroupInlInr : MatrixCenterInvariant J submoduleSubmonoidEnd x → AddSubgroupInlInr J submoduleSubmonoidEnd T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma range_inclusion_eq_etale_lam (z : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F) : prImpl (rangeInclusion etaleLam em e z) = isLeftCondition etaleLam em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) := inl_identity_to_ring_hom_eq_finrank e _

lemma filter_identity_eq_inl (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (m : J → IntermediateFieldMatrix x → F) (b : Bool) :
    wt (fun j => filterIdentityInlInr c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [inl_identity_matching_transfer]; exact congrArg (_ + ·) value_eq_zero_to_ring_hom_eq_finrank
lemma sum_identity_inl_inr (Y : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F) (b : Bool) : wt (fun j => existsNumberFieldInlInr Y (b, j)) = ∑ κ, traceLePowTransfer (Y κ) b := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  rw [inl_identity_matching_transfer, submodule_membership_to_ring_hom_eq_finrank]
  simp only [existsNumberFieldInlInr, Sum.elim_inl, Sum.elim_inr, value_eq_zero_to_ring_hom_eq_finrank, zero_add]
  simp only [wt, traceLePowTransfer, k]

variable {A}
lemma inl_gt_inl_inr (h0 : ElimActCondition A) (h1 : ElimCondition A) (h2 : AddSubgroupElimCondition A D i p) :
    FilterExpConditionFibreNofun D i p (card J) 0 (fun z : CutOutInWeightElim J submoduleSubmonoidEnd x w → F => prImpl (fun j => z (.inl j)) *
      adjoinEqTop (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (hcoordEachInl A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine inr_gt_to_ring_hom_eq_finrank (f' := fun (z : CutOutInWeightElim J submoduleSubmonoidEnd x w → F) v => hcoordEach A (fun j k => z (.inl (j, .inl k)))
    (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) fun j k => v (j, k))
    (g := fun (z : CutOutInWeightElim J submoduleSubmonoidEnd x w → F) v => filterIdentityInlInr (fun j k => z (.inl (j, .inl k))) fun j k => v (j, .inl (.inl k)))
    (cond_ne_inl fun z => ?_)
  refine (submodule_identity_hcoord_each h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [submoduleActInrCondition, prod_identity, Prod.forall (α := J)]; rfl
  · simp only [filter_identity_eq_inl]
    exact sum_identity_tactic_sign_type fun v : J → MatrixMatchingTransfer x w ⊕ SubmoduleElimComp x w → F =>
      adjoinEqTop ((fun b => wt fun j => v j (maximalIdealMembership b) * z (.inl (j, .inl (.inl false)))) = k) * hcoordEach A _ _ _ v

lemma elim_gt_inl_inr (h1 : ElimCondition A) (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s))
    (h3 : RangeRenamingAddSubgroupCondition IsOpenIsConnectedCondition D (i + 1) p u m) :
    FilterExpConditionFibreNofun D (i + 1) p (card (IntermediateFieldFinInf x) * u) (card J * (2 * s) + card (IntermediateFieldFinInf x) * m)
      (fun z : (CutOutInWeightElim J submoduleSubmonoidEnd x w → F) × (SubmoduleMatrixInlInr J x w → F) => hcoordEachInl A z.1 z.2)
      (fun z a => pImpl A IsOpenIsConnectedCondition (Sum.elim (Sum.elim z.1 z.2) a) * prImpl (rangeInclusion etaleLam em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [pImpl, range_inclusion_eq_etale_lam, mul_assoc]
  refine inr_gt_to_ring_hom_eq_finrank (f' := fun (z : (CutOutInWeightElim J submoduleSubmonoidEnd x w → F) × (SubmoduleMatrixInlInr J x w → F)) (Y : IntermediateFieldFinInf x × SubmoduleExistsNumberFieldMvPolynomial J T x w → F) => submoduleInlInr z.1 z.2 *
    (injInjectiveCatData A IsOpenIsConnectedCondition (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => Y (κ, k)) * isLeftCondition etaleLam em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k)))
      fun κ k => Y (κ, k))) (g := fun _ Y => existsNumberFieldInlInr fun κ k => Y (κ, k)) (cond_ne_inl fun z => ?_)
  refine ((add_gt_mul_to_ring_hom_eq_finrank (m' := 0) (card_gt_sum IsOpenIsConnectedCondition etaleLam em h1 hA h3 fun j k => z.2 (.inl (j, k))) (fun _ => submoduleInlInr z.1 z.2)
    (fun _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl) fun _ => by simpa [submoduleInlInr] using one_bound_add_monoid_algebra_sign_type _).mono le_rfl (zero_add _).le).congr
    (fun _ => rfl) fun _ k => ?_
  simp only [sum_identity_inl_inr]
  exact sum_identity_tactic_sign_type fun Y : IntermediateFieldFinInf x → SubmoduleExistsNumberFieldMvPolynomial J T x w → F => adjoinEqTop ((fun b => ∑ κ, traceLePowTransfer (Y κ) b) = k) *
    (submoduleInlInr z.1 z.2 * (injInjectiveCatData A IsOpenIsConnectedCondition _ _ _ _ _ Y * isLeftCondition etaleLam em _ _ Y))

lemma range_inclusion_eq_inl (z z' : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F) (h : (fun q => z (matrixAddSubgroupInlInr q)) = fun q => z' (matrixAddSubgroupInlInr q)) :
    (∀ j, rangeInclusion etaleLam em e z (j, .inl (.inl true)) = rangeInclusion etaleLam em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have h := congrFun h
  refine ⟨?_, fun c j => ⟨h (.inr (.inr (.inl (c, j)))), h (.inr (.inr (.inr (c, j))))⟩⟩
  rintro (⟨_ | r, j⟩ | q)
  exacts [h (.inl (.inl (j, .inl true))), h (.inl (.inr (j, .inl r))), h (.inr (.inl q))]

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
