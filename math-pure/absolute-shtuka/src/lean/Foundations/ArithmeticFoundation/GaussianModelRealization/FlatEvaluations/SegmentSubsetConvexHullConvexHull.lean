-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.PolynomialMatrixCongruence

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory
open Flat (vleft)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem exp_bound_flat_evaluations (a : KroneckerMapTraceEnd) : a.ex F G ≤ Real.exp (a.zModMaskRightNeZeroOfMul F / G) := by
  unfold KroneckerMapTraceEnd.ex
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem exp_bound_segment_subset_convex_hull_convex_hull {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → EuclideanPlane)
    (hG : 0 < G) {v : ℝ} (hvImpl : vleft y ≤ v) : (KroneckerMapTraceEnd.mvPolynomialIdentity M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  refine (exp_bound_flat_evaluations F _).trans ?_
  rw [KroneckerMapTraceEnd.z_mod_eq_vleft]
  have := Real.log_natCast_nonneg (Fintype.card M)
  gcongr

theorem shift_identity_planar_tensor_families (a : KroneckerMapTraceEnd) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact ((ite_eq_right h).trans (by rw [KroneckerMapTraceEnd.shift_eq_z_mod F a h])).trans (ite_eq_right h).symm

theorem inl_identity_segment_subset_convex_hull_convex_hull (t u : MvPolynomialMatrix A) (z : ∀ v, (evalEqZero s t u).X v) :
    (evalEqZero s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp only [evalEqZero, KroneckerMapTraceEnd.up, integral_identity_identity_evaluation_of_tags, ite_mul, zero_mul, one_mul]
  exact sum_congr rfl fun ω _ => by convert Fintype.sum_ite_eq ω _

theorem log_identity_segment_subset_convex_hull_convex_hull {t u : MvPolynomialMatrix A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0) (z : ∀ v, (evalEqZero s t u).X v) :
    (evalEqZero s t u).supportLeUniv z = t.finsuppStrictBound + u.finsuppStrictBound - s * Real.log (Fintype.card A) := by
  have : ∑ v, (evalEqZero s t u).wt v (z v) = 0 := sum_eq_zero fun v _ => by
    rcases v with l | l
    exacts [ht l _, hu l _]
  rw [KroneckerMapTraceEnd.supportLeUniv, this, zero_add]
  rfl

open Classical in
def elimPos (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : MvPolynomialMatrix M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  finsuppStrictBound := c

theorem elim_pos_gt (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    ImpCongrRightData (elimPos M q c) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right h
  wt _ _ := rfl

private theorem elim_pos_zx_condition {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ) (q' : Q' → ℝ)
    (c c' : ℝ) : (evalEqZero s (elimPos M q c) (elimPos M q' c')).ZXCondition
      ((KroneckerMapTraceEnd.mvPolynomialIdentity M (evalEqZero s (elimPos M q c) (elimPos M q' c')).y).up (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
    fun z _ => ?_
  · rw [prod_const_one, one_mul, inl_identity_segment_subset_convex_hull_convex_hull]
    refine (Fintype.sum_eq_single (α := M) (z (.inl none)) fun ω hω => ?_).trans ?_
    · exact mul_eq_zero_of_left ((elim_pos_gt M q c).zero ω _ fun H => hω (congrFun H none).symm) _
    by_cases H : (fun l => z (.inl l)) = (fun _ => z (.inl none) : Option Q → M) ∧
        (fun l => z (.inr l)) = (fun _ => z (.inl none) : Option Q' → M)
    · have all : ∀ u, (Sum.rec (fun _ => id) (fun _ => id) u : (evalEqZero s (elimPos M q c) (elimPos M q' c')).X u → M) (z u) =
          z (.inl none) := by
        rintro (l | l)
        exacts [congrFun H.1 l, congrFun H.2 l]
      exact ((congrArg₂ (· * ·) (ite_eq_left H.1) (ite_eq_left H.2)).trans (mul_one 1)).trans
        (ite_eq_left fun u v => (all u).trans (all v).symm).symm
    · refine (mul_eq_zero.2 ((not_and_or.1 H).imp ((elim_pos_gt M q c).zero _ _) ((elim_pos_gt M q' c').zero _ _))).trans
        (ite_eq_right fun H' => H ?_).symm
      exact ⟨funext fun l => H' (.inl l) (.inl none), funext fun l => H' (.inr l) (.inl none)⟩
  · rw [log_identity_segment_subset_convex_hull_convex_hull (fun _ _ => rfl) fun _ _ => rfl]
    exact le_of_eq (by simp [KroneckerMapTraceEnd.supportLeUniv, KroneckerMapTraceEnd.up, KroneckerMapTraceEnd.mvPolynomialIdentity, elimPos])

private theorem segment_membership {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : EuclideanPlane) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  rcases (h.1.trans h.2).eq_or_lt with rfl | hα
  · rw [le_antisymm h.2 h.1]
    exact left_mem_segment _ _ _
  · refine ⟨1 - a / α, a / α, sub_nonneg.2 ((div_le_one hα).2 h.2), div_nonneg h.1 hα.le, by ring, ?_⟩
    ext i
    fin_cases i
    · simp [hα.ne']
    · simp; ring

theorem elim_pos_le_exp {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q'] {q : Q → ℝ} {q' : Q' → ℝ}
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ) (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s)
    (hG : 0 < G) :
    (evalEqZero s (elimPos M q (-(γ / 2 * Real.log (Fintype.card M)))) (elimPos M q' (-(α / 2 * Real.log (Fintype.card M))))).ex
      F G ≤ Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  refine (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (elim_pos_zx_condition q q' _ _) hG).trans ?_
  set P : Fin 4 → EuclideanPlane := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
  have top : ∀ a ∈ Set.Icc 0 γ, (!₂[a, s] : EuclideanPlane) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 2) (Set.mem_range_self 3) (segment_membership ha s)
  have low : ∀ a ∈ Set.Icc 0 α, (!₂[a, 0] : EuclideanPlane) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1) (segment_membership ha 0)
  have hV : vleft P ≤ s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    rw [hP, vleft_eq_pow hα hγ hs.le]
    have h₁ := (pow_bound_in_proof_exists_flat (x := 0 - 0) hs).2
    have h₂ := (pow_bound_in_proof_exists_flat (x := α - γ) hs).2
    have h₃ : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by field_simp; ring
    have h₄ : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
    linarith
  rw [KroneckerMapTraceEnd.exp_identity_eval_eq_zero]
  refine (mul_le_mul_of_nonneg_left (exp_bound_segment_subset_convex_hull_convex_hull F M _ hG ((vleft_bound _ P ?_).trans hV))
    (Real.exp_pos _).le).trans_eq ?_
  · rintro ((_ | p) | (_ | p))
    · convert top 0 ⟨le_rfl, hγ⟩ using 1
      exact zero_add _
    · convert top _ (hq p) using 1
      ext i
      fin_cases i <;> simp [evalEqZero, integral_identity_identity_evaluation_of_tags, KroneckerMapTraceEnd.up, elimPos]
    · convert low 0 ⟨le_rfl, hα⟩ using 1
      ext i
      fin_cases i <;> simp [evalEqZero, integral_identity_identity_evaluation_of_tags, KroneckerMapTraceEnd.up, elimPos]
    · exact low _ (hq' p)
  · rw [← Real.exp_add]
    congr 1
    ring

open Classical in
def elimSegmentSubsetConvexHullConvexHull (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (c : ℝ) : MvPolynomialMatrix Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  finsuppStrictBound := c

private theorem vleft_le_mul_segment_subset_convex_hull_convex_hull {V : Type} [Fintype V] (y : V → EuclideanPlane) (c : EuclideanPlane) {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, ‖y v‖ ≤ R) :
    vleft (fun v => y v + c) ≤ Real.pi * R := by
  have := vleft_bound_exists_flat y (fun _ => 0) hR fun v => by simpa using h v
  rwa [vleft_eq_zero, zero_add, ← vleft_identity_convex_hull_perimeters y c] at this

theorem elim_le_r {M Q : Type} [Fintype M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (c : ℝ) (l) : ‖(elimSegmentSubsetConvexHullConvexHull M q c).d l‖ ≤ R := by
  rcases l with _ | p
  exacts [norm_zero.trans_le hR, hq p]

theorem elim_le_exp {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) : (evalEqZero s (elimSegmentSubsetConvexHullConvexHull M q c) (elimSegmentSubsetConvexHullConvexHull M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  have h : (evalEqZero s (elimSegmentSubsetConvexHullConvexHull M q c) (elimSegmentSubsetConvexHullConvexHull M q c)).ZXCondition
      (((KroneckerMapTraceEnd.mvPolynomialIdentity M fun l => (elimSegmentSubsetConvexHullConvexHull M q c).d l + !₂[0, s]).mul
        (KroneckerMapTraceEnd.mvPolynomialIdentity M fun l => (elimSegmentSubsetConvexHullConvexHull M q c).d l + 0)).up (2 * c)) := by
    refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule id ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l)
      exacts [rfl, add_zero _]
    · rw [prod_const_one, one_mul, inl_identity_segment_subset_convex_hull_convex_hull, Fintype.sum_unique]
      rfl
    · rw [log_identity_segment_subset_convex_hull_convex_hull (fun _ _ => rfl) fun _ _ => rfl]
      refine le_of_eq ?_
      rw [KroneckerMapTraceEnd.supportLeUniv, sum_eq_zero (by rintro (l | l) - <;> rfl)]
      simp [KroneckerMapTraceEnd.up, KroneckerMapTraceEnd.mvPolynomialIdentity, KroneckerMapTraceEnd.mul, elimSegmentSubsetConvexHullConvexHull, two_mul]
  refine (KroneckerMapTraceEnd.ZXCondition.sum_le_card F h hG).trans ?_
  rw [KroneckerMapTraceEnd.exp_identity_eval_eq_zero, KroneckerMapTraceEnd.mul_identity_exp_mul_refl_trans_gen]
  have h₁ := fun c' => exp_bound_segment_subset_convex_hull_convex_hull F M _ hG (vleft_le_mul_segment_subset_convex_hull_convex_hull _ c' hR (elim_le_r (M := M) hR hq c))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen _ _ _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem comap_submodule_identity_segment_subset_convex_hull_convex_hull (e : B ≃ A) (t u : MvPolynomialMatrix A) :
    (evalEqZero s (t.comapSubmodule e) (u.comapSubmodule e)).ex F G = (evalEqZero s t u).ex F G := by
  rw [← adjoin_identity_identity, ← adjoin_identity_identity, comap_submodule_identity_planar_tensor_families F e s G (fun _ : Unit => t) fun _ : Unit => u]

private theorem product_submodules_gt_succ {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, MvPolynomialMatrix (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}
    (h : ∀ i, ImpCongrRightData (e i) (ψ i)) :
    (MvPolynomialMatrix.productSubmodules e).ZXCondition (((e 0).mul (MvPolynomialMatrix.productSubmodules fun i : Fin q => e i.succ)).comapSubmodule (Fin.consEquiv M).symm) := by
  refine z_x_condition_polynomial_matrix_congruence (ImpCongrRightData.product_submodules h) (((h 0).mul (ImpCongrRightData.product_submodules fun i : Fin q => h i.succ)).comap_submodule _) ?_ ?_
    (Fin.sum_univ_succ fun i => (e i).finsuppStrictBound).le
  · rintro ⟨i, l⟩
    induction i using Fin.cases with
    | zero => exact .inr ⟨.inl l, rfl⟩
    | succ i => exact .inr ⟨.inr ⟨i, l⟩, rfl⟩
  · rintro ⟨i, l⟩ ω ω' H
    induction i using Fin.cases with
    | zero => exact H (.inl l) rfl
    | succ i => exact H (.inr ⟨i, l⟩) rfl

theorem product_submodules_le_prod (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, MvPolynomialMatrix (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, ImpCongrRightData (t i) (ψ i)) (hu : ∀ i, ImpCongrRightData (u i) (ψ' i)) :
    (evalEqZero s (MvPolynomialMatrix.productSubmodules t) (MvPolynomialMatrix.productSubmodules u)).ex F G ≤ ∏ i, (evalEqZero s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    have h : ∀ {e : ∀ i, MvPolynomialMatrix (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}, (∀ i, ImpCongrRightData (e i) (ψ i)) →
        (MvPolynomialMatrix.productSubmodules e).ZXCondition (MvPolynomialMatrix.sub_polynomial_matrix_congruence _) := fun h =>
      z_x_condition_polynomial_matrix_congruence (ImpCongrRightData.product_submodules h) (ImpCongrRightData.sub_polynomial_matrix_congruence _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [MvPolynomialMatrix.productSubmodules, MvPolynomialMatrix.sub_polynomial_matrix_congruence])
    refine (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_in_proof_comap_submodule (h ht) (h hu)) hG).trans_eq ?_
    have : Nonempty (∀ i, M i) := ⟨fun i => i.elim0⟩
    rw [one_identity_comap_submodule F hs, Fin.prod_univ_zero]
  | succ q ih =>
    refine (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_in_proof_comap_submodule (product_submodules_gt_succ ht) (product_submodules_gt_succ hu)) hG).trans ?_
    rw [comap_submodule_identity_segment_subset_convex_hull_convex_hull, mul_identity_planar_tensor_families, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (ih (fun i => ht i.succ) fun i => hu i.succ) (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen _ _ _)

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
