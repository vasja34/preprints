-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.RecLoc
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.PropextHl

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def MvPolynomialMatrix.labGtRec (e : MvPolynomialMatrix A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)] (lab : ∀ p, A → M p)
    (q : Q → EuclideanPlane) : MvPolynomialMatrix A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  hFinitePlaceIdentity := Sum.rec e.hFinitePlaceIdentity inferInstance
  T ω z := if ∀ p, z (.inr p) = lab p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  finsuppStrictBound := e.finsuppStrictBound

def MvPolynomialMatrix.LabConvexHullCondition (e' e : MvPolynomialMatrix A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (lab : ∀ p, A → M p) (q : Q → EuclideanPlane),
    e'.ZXCondition (e.labGtRec M lab q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = lab p ω

def MvPolynomialMatrix.ZXConditionCondition (R : ℝ) (e' e : MvPolynomialMatrix A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → EuclideanPlane), (∀ p, ‖q p‖ ≤ R) ∧ e'.ZXCondition (e.labGtRec (fun _ => Unit) (fun _ _ => ()) q)

namespace MvPolynomialMatrix
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem lab_eq_aeval_identity (e : MvPolynomialMatrix A) (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω z) :
    (e.labGtRec M lab q).T ω z = aevalIdentitySubmonoid (∀ p, z (.inr p) = lab p ω) * e.T ω fun l => z (.inl l) := aeval_identity_identity_trans _

private theorem lab_eq_inl_self_sum_of_is_empty (e : MvPolynomialMatrix A) (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) (z) :
    (e.labGtRec M lab q).supportLeUniv z = e.supportLeUniv fun l => z (.inl l) := by
  refine congrArg (· + e.finsuppStrictBound) ((Fintype.sum_sum_type fun l => (e.labGtRec M lab q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

private def recGt (e : MvPolynomialMatrix A) (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.labGtRec M lab q).X l := Sum.rec y fun p => lab p ω

private theorem inl_identity_fam_box (e : MvPolynomialMatrix A) (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω y) :
    (e.labGtRec M lab q).supportLeUniv (recGt e lab q ω y) = e.supportLeUniv y := lab_eq_inl_self_sum_of_is_empty ..

private theorem IndexMatrixCondition.lab_gt_rec {P : A → Type} [∀ ω, Fintype (P ω)] {e : MvPolynomialMatrix A} {n c} (h : e.IndexMatrixCondition (P := P) n c)
    (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) :
    (e.labGtRec M lab q).IndexMatrixCondition (fun ω y => recGt e lab q ω (n ω y)) c := fun ω x => by
  refine (lab_eq_aeval_identity ..).trans ((congrArg _ (h ..)).trans ((mul_sum ..).trans ?_))
  refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  refine (aeval_identity_identity_planar_tensor_families _ _).symm.trans (congrArg aevalIdentitySubmonoid (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | p)
    exacts [congrFun H.2 l, H.1 p]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem lab_self_sum_of_is_empty (e : MvPolynomialMatrix A) (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) : e.ZXCondition (e.labGtRec M lab q) :=
  ((IndexMatrixCondition.self e).det_log ((IndexMatrixCondition.self e).lab_gt_rec lab q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun _ _ => (inl_identity_fam_box ..).ge).eval_distinct fun l => .inr ⟨.inl l, rfl⟩

private theorem lab_lab {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)] (e : MvPolynomialMatrix A) (f : MvPolynomialMatrix B)
    (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) (lab' : ∀ p, B → M' p) (q' : Q' → EuclideanPlane) {N : Q ⊕ Q' → Type} {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → lab p ω.1 = lab p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → lab' p ω.2 = lab' p ω'.2) :
    ((e.labGtRec M lab q).mul (f.labGtRec M' lab' q')).ZXCondition ((e.mul f).labGtRec N lb (Sum.elim q q')) := by
  refine ((((IndexMatrixCondition.self e).lab_gt_rec lab q).mul ((IndexMatrixCondition.self f).lab_gt_rec lab' q')).det_log
    (((IndexMatrixCondition.self e).mul (IndexMatrixCondition.self f)).lab_gt_rec lb _) ?_ fun ω y => le_of_eq ?_).eval_distinct ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' H
    exacts [H (.inl (.inl l)) rfl, h p ω ω' (H (.inr (.inl p)) rfl), H (.inl (.inr l)) rfl,
      h' p ω ω' (H (.inr (.inr p)) rfl)]
  · rw [add_identity_propext_hl, inl_identity_fam_box, inl_identity_fam_box, inl_identity_fam_box, add_identity_propext_hl]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem lab_gt_self_sum_of_is_empty (a : ι → MvPolynomialMatrix A) {Q : ι → Type} [∀ i, Fintype (Q i)] {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (lab : ∀ i p, A → M i p) (q : ∀ i, Q i → EuclideanPlane) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ lab i p ω.2 = lab i p ω'.2) :
    (detEqFromCols fun i => (a i).labGtRec (M i) (lab i) (q i)).ZXCondition ((detEqFromCols a).labGtRec N lb fun p => q p.1 p.2) := by
  let a' := fun i => (a i).labGtRec (M i) (lab i) (q i)
  have toLexIdentity (i l j ω) (y : ∀ l, (a j).X l) :
      supIdentity a' j (recGt (a j) (lab j) (q j) ω y) (some ⟨i, .inl l⟩) = supIdentity a j y (some ⟨i, l⟩) := by
    by_cases hj : i = j
    · subst hj
      exact (sup_identity_identity_trans (a := a') _ _).trans (sup_identity_identity_trans y l).symm
    · exact (sup_identity_eq_none (a := a') _ hj _).trans (sup_identity_eq_none y hj l).symm
  have new (i p ω) (y : ∀ l, (a i).X l) :
      supIdentity a' i (recGt (a i) (lab i) (q i) ω y) (some ⟨i, .inr p⟩) = some (lab i p ω) := sup_identity_identity_trans (a := a') _ _
  refine ((IndexMatrixCondition.det_eq_from_cols fun i => (IndexMatrixCondition.self (a i)).lab_gt_rec (lab i) (q i)).det_log
    ((IndexMatrixCondition.det_eq_from_cols fun i => IndexMatrixCondition.self (a i)).lab_gt_rec lb _) ?_ fun ω y => le_of_eq ?_).eval_distinct ?_
  · rintro (_ | ⟨i, l | p⟩) ⟨j, ω⟩ y ⟨j', ω'⟩ y' H
    · exact H (.inl none) rfl
    · exact (toLexIdentity i l j ω y).trans ((H (.inl (some ⟨i, l⟩)) rfl).trans (toLexIdentity i l j' ω' y').symm)
    · have H' := H (.inr ⟨i, p⟩) rfl
      by_cases hj : j = i
      · obtain ⟨hj', e⟩ := h i p _ _ H' hj
        subst hj
        obtain rfl : j' = j := hj'
        exact (new _ p ω y).trans ((congrArg some e).trans (new _ p ω' y').symm)
      · have hj' : j' ≠ i := fun hj' => hj (h i p _ _ H'.symm hj').1
        exact (sup_identity_eq_none (a := a') _ (Ne.symm hj) _).trans (sup_identity_eq_none (a := a') _ hj'.symm _).symm
  · exact (sup_identity_identity_det_eq_from_cols (a := a') _).trans ((inl_identity_fam_box ..).trans ((inl_identity_fam_box ..).trans (sup_identity_identity_det_eq_from_cols y)).symm)
  · rintro (_ | ⟨i, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨i, l⟩), rfl⟩, .inr ⟨.inr ⟨i, p⟩, rfl⟩]

private theorem lab_identity_self_sum_of_is_empty (e : MvPolynomialMatrix A) {N : Type} [Nonempty N] (lab : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = lab ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = lab ω := by
  have h' (l) : ∃ r : e.X l → N, l ∈ S → ∀ ω x, e.T ω x ≠ 0 → r (x l) = lab ω := by
    by_cases hl : l ∈ S
    · exact (h l hl).imp fun _ hr _ => hr
    · exact ⟨fun _ => Classical.arbitrary N, fun hl' => absurd hl' hl⟩
  choose r hr using h'
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end MvPolynomialMatrix

section

theorem MvPolynomialMatrix.ZXCondition.empty_elim {e e' : MvPolynomialMatrix A} (h : e'.ZXCondition e) : e'.LabConvexHullCondition e :=
  ⟨Empty, inferInstance, fun _ => Unit, inferInstance, fun _ _ => (), Empty.elim, h.trans (MvPolynomialMatrix.lab_self_sum_of_is_empty ..),
    fun p => p.elim⟩
theorem MvPolynomialMatrix.ZXCondition.empty_elim_self_sum_of_is_empty {e e' : MvPolynomialMatrix A} (h : e'.ZXCondition e) (R : ℝ) : e'.ZXConditionCondition R e :=
  ⟨Empty, inferInstance, Empty.elim, fun p => p.elim, h.trans (MvPolynomialMatrix.lab_self_sum_of_is_empty ..)⟩
theorem MvPolynomialMatrix.LabConvexHullCondition.up {e e' : MvPolynomialMatrix A} (h : e'.LabConvexHullCondition e) (c : ℝ) : (e'.up c).LabConvexHullCondition (e.up c) :=
  let ⟨Q, _, M, _, lab, q, h, hq⟩ := h
  ⟨Q, _, M, _, lab, q, h.up le_rfl, hq⟩
theorem MvPolynomialMatrix.ZXConditionCondition.up {R : ℝ} {e e' : MvPolynomialMatrix A} (h : e'.ZXConditionCondition R e) (c : ℝ) : (e'.up c).ZXConditionCondition R (e.up c) :=
  let ⟨Q, _, q, hq, h⟩ := h
  ⟨Q, _, q, hq, h.up le_rfl⟩
theorem MvPolynomialMatrix.LabConvexHullCondition.mul {e e' : MvPolynomialMatrix A} {f f' : MvPolynomialMatrix B} (h : e'.LabConvexHullCondition e) (h' : f'.LabConvexHullCondition f) :
    (e'.mul f').LabConvexHullCondition (e.mul f) := by
  obtain ⟨Q, _, M, _, lab, q, h, hq⟩ := h
  obtain ⟨Q', _, M', _, lab', q', h', hq'⟩ := h'
  let N : Q ⊕ Q' → Type := Sum.rec (fun p => Option (M p)) fun p => Option (M' p)
  let fin : ∀ p, Fintype (N p) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option _)))
    fun _ => inferInstanceAs (Fintype (Option _))
  let lb : ∀ p, A × B → N p := Sum.rec (fun p ω => some (lab p ω.1)) fun p ω => some (lab' p ω.2)
  refine ⟨_, inferInstance, N, fin, lb, Sum.elim q q', (h.mul h').trans (MvPolynomialMatrix.lab_lab e f lab q lab' q' lb
    (fun _ _ _ => Option.some.inj) fun _ _ _ => Option.some.inj), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hS, hr⟩ := hq p
    refine ⟨Sum.inl '' S, Sum.rec (fun l x => some (r l x)) fun _ _ => none,
      (Set.image_image (MvPolynomialMatrix.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hS, hr⟩ := hq' p
    refine ⟨Sum.inr '' S, Sum.rec (fun _ _ => none) fun l x => some (r l x),
      (Set.image_image (MvPolynomialMatrix.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (right_ne_zero_of_mul hx) l hl)
theorem MvPolynomialMatrix.ZXConditionCondition.mul {R : ℝ} {e e' : MvPolynomialMatrix A} {f f' : MvPolynomialMatrix B} (h : e'.ZXConditionCondition R e) (h' : f'.ZXConditionCondition R f) :
    (e'.mul f').ZXConditionCondition R (e.mul f) := by
  obtain ⟨Q, _, q, hq, h⟩ := h
  obtain ⟨Q', _, q', hq', h'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim q q', Sum.rec hq hq', (h.mul h').trans
    (MvPolynomialMatrix.lab_lab e f _ _ _ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem MvPolynomialMatrix.lab_lab_gt {a a' : ι → MvPolynomialMatrix A} (h : ∀ i, (a' i).LabConvexHullCondition (a i)) : (detEqFromCols a').LabConvexHullCondition (detEqFromCols a) := by
  choose Q _ M _ lab q h S r hS hr using h
  let lb (p : Σ i, Q i) (ω : ι × A) : Option (M p.1 p.2) := if ω.1 = p.1 then some (lab p.1 p.2 ω.2) else none
  refine ⟨_, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2, (relation_refl_trans_gen h).trans
    (lab_gt_self_sum_of_is_empty a lab q lb fun i p ω ω' e hω => ?_), fun ⟨i, p⟩ => ?_⟩
  · have e' : some (lab i p ω.2) = lb ⟨i, p⟩ ω' := (ite_eq_left hω).symm.trans e
    have hScIdentitySelfSumOfIsEmpty : ω'.1 = i := not_not.1 fun hScIdentitySelfSumOfIsEmpty => by cases e'.trans (ite_eq_right hScIdentitySelfSumOfIsEmpty)
    exact ⟨hScIdentitySelfSumOfIsEmpty, Option.some.inj (e'.trans (ite_eq_left hScIdentitySelfSumOfIsEmpty))⟩
  · obtain ⟨r', hr'⟩ := lab_identity_self_sum_of_is_empty (detEqFromCols a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S i p) (by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨Option.map (r i p l), fun ⟨j, ω⟩ x hx => ?_⟩
      obtain ⟨y, rfl⟩ := strict_mono_eq_valuation hx
      by_cases hj : j = i
      · subst hj
        rw [sup_identity_identity_sup_identity] at hx
        exact (congrArg _ (sup_identity_identity_trans y l)).trans ((congrArg some (hr j p ω y hx l hl)).trans (ite_eq_left rfl).symm)
      · exact (congrArg _ (sup_identity_eq_none y (Ne.symm hj) l)).trans (ite_eq_right hj).symm)
    exact ⟨_, r', (Set.image_image ..).symm ▸ hS i p, hr'⟩
end

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (k : B → A → ℚ)
include hG

private theorem lab_le_exp_self_sum_of_is_empty {M Q : Type} [Fintype M] [Fintype Q] (lab : A → M) (q : Q → EuclideanPlane) {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = lab ω) {δ : ℝ}
    (hδ : sinInProof (u.d '' S ∪ Set.range q) ≤ sinInProof (u.d '' S) + δ) :
    (integral_identity_identity_evaluation_of_tags s t (u.labGtRec (fun _ => M) (fun _ => lab) q) k).ex F G ≤
      (integral_identity_identity_evaluation_of_tags s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨dimSelfSumOfIsEmpty⟩⟩
  · rw [KroneckerMapTraceEnd.value_eq_zero_mv_polynomial_matrix_shift F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..) (Real.exp_pos _).le
  let a := integral_identity_identity_evaluation_of_tags s t u k
  let S' : Finset a.V := univ.filter fun v => v ∈ Sum.inr '' S
  let c : ∀ v, a.X v → M := Sum.rec (fun _ _ => lab dimSelfSumOfIsEmpty) r
  have hc : a.ExpMulConditionExpMulReflTransGen S' c := fun z hz => by
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have hvImpl : ∀ v ∈ S', c v (z v) = lab α := fun v hvImpl => by
      obtain ⟨l, hl, rfl⟩ := (mem_filter.1 hvImpl).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v h w h' => (hvImpl v h).trans (hvImpl w h').symm
  have hS' : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext p
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨⟨.inr l, mem_filter.2 ⟨mem_univ _, l, hl, rfl⟩⟩, e⟩⟩
    rintro ⟨⟨v, hvImpl⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_filter.1 hvImpl).2
    exact ⟨l, hl, rfl⟩
  have h₁ : (integral_identity_identity_evaluation_of_tags s t (u.labGtRec (fun _ => M) (fun _ => lab) q) k).ZXCondition (a.recGt (.inr l₀) (c (.inr l₀)) q) := by
    refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule (Sum.elim (Sum.map id .inl) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | p) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((aeval_identity_identity_trans _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
        (sum_congr rfl fun α _ => (mul_left_comm ..).trans (congrArg _ (Eq.trans ?_ (MvPolynomialMatrix.lab_eq_aeval_identity ..).symm))))))
      by_cases hα : u.T α (fun l => z (.inr (.inl l))) = 0
      · exact (mul_eq_zero_of_right _ hα).trans (mul_eq_zero_of_right _ hα).symm
      · exact congrArg (fun m => aevalIdentitySubmonoid (∀ p, z (.inr (.inr p)) = m) * _) (hr α _ hα l₀ h₀)
    · refine ((inl_identity_mv_polynomial_matrix_shift ..).trans (Eq.symm ((KroneckerMapTraceEnd.inl_identity_fam_box ..).trans ((inl_identity_mv_polynomial_matrix_shift ..).trans ?_)))).le
      exact congrArg₂ (· + ·) rfl (MvPolynomialMatrix.lab_eq_inl_self_sum_of_is_empty u (fun _ => lab) q fun l => z (.inr l)).symm
  refine (h₁.sum_le_card F hG).trans ((KroneckerMapTraceEnd.exp_bound_decidable_eq F a S' c hc (mem_filter.2 ⟨mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  rw [vleft_eq_range, vleft_eq_range, Set.Sum.elim_range, hS']
  have h₂ := KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F G a
  have h₃ := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
  linarith

private theorem lab_refl_le {u' : MvPolynomialMatrix A} (h : u'.LabConvexHullCondition u) : (integral_identity_identity_evaluation_of_tags s t u' k).ex F G ≤ (integral_identity_identity_evaluation_of_tags s t u k).ex F G := by
  classical
  obtain ⟨Q, _, M, _, lab, q, h, hq⟩ := h
  refine ((z_x_condition_mv_polynomial_matrix_shift (MvPolynomialMatrix.ZXCondition.refl_impl t) h k).sum_le_card F hG).trans ?_
  rcases isEmpty_or_nonempty A with hA | ⟨⟨dimSelfSumOfIsEmpty⟩⟩
  · rw [KroneckerMapTraceEnd.value_eq_zero_mv_polynomial_matrix_shift F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..
  suffices H : ∀ D : Finset Q, (integral_identity_identity_evaluation_of_tags s t (u.labGtRec M (D.piecewise lab fun p _ => lab p dimSelfSumOfIsEmpty) q) k).ex F G ≤
      (integral_identity_identity_evaluation_of_tags s t u k).ex F G by simpa using H univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine (shift_uncurry (MvPolynomialMatrix.Loc.refl_impl t) (((MvPolynomialMatrix.IndexMatrixCondition.self u).lab_gt_rec _ q).det_log (MvPolynomialMatrix.IndexMatrixCondition.self u) ?_
      fun _ _ => (MvPolynomialMatrix.inl_identity_fam_box ..).le) k).eval_distinct.sum_le_card F hG
    rintro (l | p) ω y ω' y' H
    exacts [H l rfl, rfl]
  | insert p D hp ih =>
    obtain ⟨S, r, hS, hr⟩ := hq p
    obtain ⟨_, l₀, h₀, -⟩ : (u.d '' S).Nonempty := convexHull_nonempty_iff.1 ⟨_, hS⟩
    let lb := D.piecewise lab fun p _ => lab p dimSelfSumOfIsEmpty
    have hbdImpl : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have h₁ := lab_le_exp_self_sum_of_is_empty (F := F) (s := s) hG t (u.labGtRec M lb q) k (lab p) (fun _ : Unit => q p)
      (S := Sum.inl '' S) ⟨l₀, h₀, rfl⟩ (Sum.rec r fun _ _ => lab p dimSelfSumOfIsEmpty) (δ := 0) (by
        rintro ω x hx _ ⟨l, hl, rfl⟩
        exact hr ω _ (right_ne_zero_of_mul ((MvPolynomialMatrix.lab_eq_aeval_identity ..).symm.trans_ne hx)) l hl) (by
        rw [add_zero, show (u.labGtRec M lb q).d '' (Sum.inl '' S) = u.d '' S from Set.image_image ..,
          ← convex_hull_identity hbdImpl]
        exact eq_empty_or_nonempty_value_nonneg_le (Set.union_subset (subset_convexHull ..) (Set.range_subset_iff.2 fun _ => hS))
          (isBounded_convexHull.2 hbdImpl))
    rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h₁
    refine le_trans ((shift_uncurry (MvPolynomialMatrix.Loc.refl_impl t) (((MvPolynomialMatrix.IndexMatrixCondition.self u).lab_gt_rec _ q).det_log
      (((MvPolynomialMatrix.IndexMatrixCondition.self u).lab_gt_rec lb q).lab_gt_rec _ _) ?_ fun _ _ => le_of_eq ?_) k).eval_distinct.sum_le_card F hG) (h₁.trans ih)
    · rintro (l | p') ω y ω' y' H
      · exact H (.inl (.inl l)) rfl
      · change (insert p D).piecewise lab (fun p _ => lab p dimSelfSumOfIsEmpty) p' ω =
          (insert p D).piecewise lab (fun p _ => lab p dimSelfSumOfIsEmpty) p' ω'
        by_cases hp' : p' = p
        · subst hp'
          rw [piecewise_insert_self]
          exact H (.inr ()) rfl
        · rw [piecewise_insert_of_ne _ _ _ hp']
          exact H (.inl (.inr p')) rfl
    · rw [MvPolynomialMatrix.inl_identity_fam_box, MvPolynomialMatrix.inl_identity_fam_box, MvPolynomialMatrix.inl_identity_fam_box]

private theorem exp_bound_self_sum_of_is_empty {R : ℝ} (hR : 0 ≤ R) {a a' : ι → MvPolynomialMatrix A} (h : ∀ i, (a' i).ZXConditionCondition R (a i))
    (k : B → ι × A → ℚ) : (integral_identity_identity_evaluation_of_tags s t (MvPolynomialMatrix.detEqFromCols a') k).ex F G ≤
      (integral_identity_identity_evaluation_of_tags s t (MvPolynomialMatrix.detEqFromCols a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  choose Q _ q hq h using h
  refine ((z_x_condition_mv_polynomial_matrix_shift (MvPolynomialMatrix.ZXCondition.refl_impl t) ((MvPolynomialMatrix.relation_refl_trans_gen h).trans (MvPolynomialMatrix.lab_gt_self_sum_of_is_empty a _ q (N := fun _ => ι)
    (fun _ => Prod.fst) fun i p ω ω' e hω => ⟨e.symm.trans hω, rfl⟩)) k).sum_le_card F hG).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [KroneckerMapTraceEnd.value_eq_zero_mv_polynomial_matrix_shift F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..) (Real.exp_pos _).le
  refine lab_le_exp_self_sum_of_is_empty hG t (MvPolynomialMatrix.detEqFromCols a) k Prod.fst _ (S := {none}) rfl
    (Option.rec id fun _ _ => Classical.arbitrary ι) ?_ ?_
  · rintro ω x hx _ rfl
    exact not_not.1 (mt MvPolynomialMatrix.value_eq_zero_sup_identity hx)
  · refine (add_bound_exists_flat (Set.toFinite _).isBounded hR ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) hR) _)
    rintro _ (hp | ⟨p, rfl⟩)
    · exact ⟨_, hp, (dist_self _).trans_le hR⟩
    · exact ⟨0, ⟨none, rfl, rfl⟩, (dist_zero_right _).trans_le (hq p.1 p.2)⟩
end link

theorem exp_identity_mul_le_mul_of_nonneg_left_le {s G : ℝ} (hG : 0 < G) {b b' : κ → MvPolynomialMatrix A} {a a' : ι → MvPolynomialMatrix A} (hb : ∀ k, (b' k).LabConvexHullCondition (b k))
    (ha : ∀ i, (a' i).LabConvexHullCondition (a i)) (m : Matrix κ ι ℚ) : (adjoinIdentity s b' a' m).ex F G ≤ (adjoinIdentity s b a m).ex F G := by
  rw [adjoinIdentity, adjoinIdentity, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, KroneckerMapTraceEnd.exp_identity_eval_eq_zero]
  refine mul_le_mul_of_nonneg_left ((lab_refl_le hG _ _ _ (MvPolynomialMatrix.lab_lab_gt ha)).trans ?_) (Real.exp_pos _).le
  rw [add_zero_fin_cases_gt, add_zero_fin_cases_gt F G s (MvPolynomialMatrix.detEqFromCols b)]
  exact lab_refl_le hG _ _ _ (MvPolynomialMatrix.lab_lab_gt hb)

theorem exp_bound_mv_polynomial_matrix {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → MvPolynomialMatrix A} {a a' : ι → MvPolynomialMatrix A}
    (hb : ∀ k, (b' k).ZXConditionCondition R (b k)) (ha : ∀ i, (a' i).ZXConditionCondition R (a i)) (m : Matrix κ ι ℚ) :
    (adjoinIdentity s b' a' m).ex F G ≤ (adjoinIdentity s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  rw [adjoinIdentity, adjoinIdentity, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, mul_assoc, add_comm (Real.log _), mul_add, add_div, Real.exp_add,
    ← mul_assoc (KroneckerMapTraceEnd.ex ..)]
  refine mul_le_mul_of_nonneg_left ((exp_bound_self_sum_of_is_empty hG _ hR ha _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [add_zero_fin_cases_gt, add_zero_fin_cases_gt F G s (MvPolynomialMatrix.detEqFromCols b)]
  exact exp_bound_self_sum_of_is_empty hG _ hR hb _

variable {I : Finset BinaryIndex} {j : ℕ} {x : PartitionPath BinaryIndex} {E E' : Finset ℝ}

private def recLab (x : PartitionPath BinaryIndex) (E : Finset ℝ) (ω : UniformDyadicSample I j) : ∀ l, (cMFieldPropertiesPlanarTensorFamilies I j x E).X l :=
  Option.rec ω fun e => ω.lab (x e)

private theorem rec_lab_gt_one (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    (cMFieldPropertiesPlanarTensorFamilies I j x E).IndexMatrixCondition (fun ω (_ : Unit) => recLab x E ω) fun _ _ => 1 := fun ω z => by
  rw [Fintype.sum_unique]
  refine (aeval_identity_identity_trans 1).trans (congrArg (aevalIdentitySubmonoid · * 1) (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (_ | e)
    exacts [H.1, H.2 e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem sum_const_zero_zero_add_eq (z) : (cMFieldPropertiesPlanarTensorFamilies I j x E).supportLeUniv z = -ioiLogUniv x I j :=
  (congrArg (· + _) sum_const_zero).trans (zero_add _)

theorem det_log_eval_distinct (h : E ⊆ E') : (cMFieldPropertiesPlanarTensorFamilies I j x E).ZXCondition (cMFieldPropertiesPlanarTensorFamilies I j x E') := by
  refine ((rec_lab_gt_one x E).det_log (rec_lab_gt_one x E') ?_ fun _ _ => ((sum_const_zero_zero_add_eq _).trans (sum_const_zero_zero_add_eq _).symm).le).eval_distinct ?_
  · rintro (_ | e) ω _ ω' _ H
    exacts [H none rfl, H (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem top_identity_self_sum_of_is_empty (hx : x.IsFinitelySupportedFiltration) (hE : RenamingConditionUniformDyadicSamples x E) {t : ℝ} (ht : 0 < t) (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨u, hu⟩ := hx.high
  rcases le_total u t with hut | hut
  · exact top_le_iff.1 (hu.ge.trans (hx.mono hut))
  · exact (hE.2 t u ht hut fun e he => .inl (h e he)).trans hu

theorem exists_lab_cm_field_properties (hx : x.IsFinitelySupportedFiltration) (hE : RenamingConditionUniformDyadicSamples x E) (hEImpl : ∀ e ∈ E', 0 < e) {R : ℝ} (hR : ∀ e ∈ E', e * derivMemW j ≤ R) :
    ∃ e, (cMFieldPropertiesPlanarTensorFamilies I j x E').ZXConditionCondition R e ∧ e.LabConvexHullCondition (cMFieldPropertiesPlanarTensorFamilies I j x E) := by
  classical
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let lab (t : Q) (ω : UniformDyadicSample I j) : OnePointZModCondition I j := ω.lab (x t.1)
  let q (t : E') : EuclideanPlane := !₂[t * derivMemW j, 0]
  refine ⟨(cMFieldPropertiesPlanarTensorFamilies I j x E).labGtRec (fun _ => OnePointZModCondition I j) lab fun t => q t.1, ⟨E', inferInstance, q, fun t => ?_, ?_⟩,
    Q, inferInstance, _, inferInstance, lab, _, MvPolynomialMatrix.ZXCondition.refl_impl _, fun ⟨t, ht⟩ => ?_⟩
  · have h : 0 ≤ (t : ℝ) * derivMemW j := mul_nonneg (hEImpl t t.2).le (Real.sqrt_nonneg _)
    simpa [q, EuclideanSpace.norm_eq, Real.sqrt_sq h] using hR t t.2
  · refine ((rec_lab_gt_one x E').det_log (((rec_lab_gt_one x E).lab_gt_rec _ _).lab_gt_rec _ q) ?_ fun _ _ => le_of_eq ?_).eval_distinct ?_
    · rintro (_ | t) ω _ ω' _ H
      · exact H (.inl (.inl none)) rfl
      by_cases ht : ∃ e ∈ E, (t : ℝ) ≤ e
      · exact H (.inl (.inr ⟨t, ht⟩)) rfl
      · change ω.lab (x t) = ω'.lab (x t)
        rw [top_identity_self_sum_of_is_empty hx hE (hEImpl t t.2) fun e he => lt_of_not_ge fun h => ht ⟨e, he, h⟩]
        exact funext fun i => filter_congr fun _ _ => iff_of_true trivial trivial
    · rw [MvPolynomialMatrix.inl_identity_fam_box, MvPolynomialMatrix.inl_identity_fam_box, sum_const_zero_zero_add_eq, sum_const_zero_zero_add_eq]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  ·
    obtain ⟨e, he, hminImpl⟩ := exists_min_image (E.filter ((t : ℝ) ≤ ·)) id (ht.imp fun _ => mem_filter.2)
    obtain ⟨heE, hte⟩ := mem_filter.1 he
    have ht₀ := hEImpl t t.2
    have he₀ := hE.1 e heE
    have hxe : x t = x e := hE.2 t e ht₀ hte fun u hu => (lt_or_ge u t).imp_right fun h => hminImpl u (mem_filter.2 ⟨hu, h⟩)
    refine ⟨{none, some ⟨e, heE⟩}, Option.rec (UniformDyadicSample.lab (x t)) fun _ => id, ?_, fun ω z hz => ?_⟩
    · have hq : q t = ((t : ℝ) / e) • (!₂[e * derivMemW j, 0] : EuclideanPlane) := by
        ext i
        fin_cases i <;> simp [q]
        field_simp
      refine Set.mem_of_eq_of_mem hq ((convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ ?_)
        (subset_convexHull ℝ _ ?_) ⟨by positivity, (div_le_one he₀).2 hte⟩)
      exacts [⟨none, .inl rfl, rfl⟩, ⟨some ⟨e, heE⟩, .inr rfl, rfl⟩]
    · obtain ⟨h₁, h₂⟩ := aeval_identity_iff_p.1 (left_ne_zero_of_mul ((aeval_identity_identity_trans 1).symm.trans_ne hz))
      rintro _ (rfl | rfl)
      · exact congrArg (UniformDyadicSample.lab (x t)) h₁
      · exact (h₂ ⟨e, heE⟩).trans (congrArg ω.lab hxe.symm)

end ArithmeticProofFramework.FlatRealization
