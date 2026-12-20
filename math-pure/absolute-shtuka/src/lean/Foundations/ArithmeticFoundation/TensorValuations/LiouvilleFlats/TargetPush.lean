-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.TargetLeLog
public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.ExpLen

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

noncomputable def euclideanSpaceSingleTargetPush (l : WeierstrassCurveSubmodule) : EuclideanPlane := EuclideanSpace.single l.1 (if l.2 then 1 else -1)

namespace IntegralPushTheory

variable {m : ℕ}

def distBoundTargetPush (m : ℕ) (e b : Bool) : TendstoFinsetSumCondition m := dist_bound_pull_eq_sum m (!b) (e != b)

def wittVectorMeasuredSystems (m : ℕ) (A : Type) [DecidableEq A] : (TendstoFinsetSumCondition m → Bool → A) → ℚ := logIdentity (distBoundTargetPush m) fun _ => A

def srcStrictBound (m : ℕ) (A B : Type) [DecidableEq A] [DecidableEq B] : (TendstoFinsetSumCondition m → (MvPolynomialMatrix (2 * m) → A) × (Bool → B)) → ℚ :=
  tensorKroneckerProduct (push elimCenterInvariant (evalIdentityCutAndInteriorCoordinates (2 * m) A)) (wittVectorMeasuredSystems m B)

section
variable {P A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem polynomial_eq_log_target_push [Nonempty A] (F : TensorValuation (TendstoFinsetSumCondition m)) :
    F.val (labelledTensor (wittVectorMeasuredSystems m A) id) = distBoundCutAndInteriorCoordinates F.d * Real.log (Fintype.card A) := by
  rw [wittVectorMeasuredSystems, F.log_identity]
  simp only [Fintype.sum_bool, distBoundTargetPush, distBoundCutAndInteriorCoordinates, id]
  simp only [Bool.not_false, Bool.not_true, Bool.bne_false, bne_self_eq_false, Bool.bne_true]
  ring

theorem log_le_polynomial [Nonempty A] {g : ℕ} (F : TensorValuation P) (y : MvPolynomialMatrix g → P) :
    ∑ e : Fin 2 × Fin g, F.d (y (e.1, false, e.2)) (y (e.1, true, e.2)) * Real.log (Fintype.card A) ≤
      F.val (labelledTensor (evalIdentityCutAndInteriorCoordinates g A) y) := by
  rw [← F.log_identity (fun (e : Fin 2 × Fin g) b => ((e.1, b, e.2) : MvPolynomialMatrix g)) (fun _ => A) y]
  refine F.finrank_bound (IsRationalTensorRestriction.sub' (fun e z => z (e.1, e.2.2)) fun z => ?_) y
  simp only [logIdentity, evalIdentityCutAndInteriorCoordinates, Prod.forall]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

theorem dist_identity_target_push (hm : 0 < m) (i : Fin 2) (j : Fin (2 * m)) :
    dist (withLpToLp (elimCenterInvariant (i, false, j))) (withLpToLp (elimCenterInvariant (i, true, j))) = 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  fin_cases i <;> simp [withLpToLp, elimCenterInvariant, Real.dist_eq] <;> field_simp <;> ring

theorem dist_eq_mul_target_push (hm : 0 < m) (a b : Bool) :
    dist (withLpToLp (dist_bound_pull_eq_sum m a b)) (withLpToLp (dist_bound_pull_eq_sum m (!a) (!b))) = 4 * √2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : 4 * √2 * (4 * √2) = 32 := by nlinarith
  rw [this]
  cases a <;> cases b <;> simp [withLpToLp, dist_bound_pull_eq_sum, Real.dist_eq, mul_div_assoc, div_self hm'] <;> norm_num

theorem log_le_comap_submodule [Nonempty A] [Nonempty B] (hm : 0 < m) (F : Flat) :
    8 * m * Real.log (Fintype.card A) + 8 * √2 * Real.log (Fintype.card B) ≤
      (F.comapSubmodule withLpToLp).val (labelledTensor (srcStrictBound m A B) id) := by
  have h1 : evalIdentityCutAndInteriorCoordinates (2 * m) A ≠ 0 := fun h => by
    simpa [evalIdentityCutAndInteriorCoordinates] using congrFun h fun _ => Classical.arbitrary A
  have h2 : wittVectorMeasuredSystems m B ≠ 0 := fun h => by
    simpa [wittVectorMeasuredSystems, logIdentity] using congrFun h fun _ _ => Classical.arbitrary B
  rw [srcStrictBound, TensorValuation.mul _ _ _ _ (push_ne_zero h1 _) h2, polynomial_eq_log_target_push, TensorValuation.push']
  refine add_le_add (le_trans (le_of_eq ?_) (log_le_polynomial _ _)) (le_of_eq ?_)
  · simp only [TensorValuation.comap_submodule_identity_tensor_valuation, F.d_eq_dist, Function.comp, id, dist_identity_target_push hm]
    simp
    ring
  · have h3 := dist_eq_mul_target_push hm true true
    have h4 := dist_eq_mul_target_push hm true false
    simp only [Bool.not_true, Bool.not_false] at h3 h4
    simp only [distBoundCutAndInteriorCoordinates, TensorValuation.comap_submodule_identity_tensor_valuation, F.d_eq_dist, h3, h4]
    ring

end

section
variable {Q : Type} [Fintype Q]

theorem coeff_eq_mv_polynomial [Nonempty Q] (D : (WeierstrassCurveSubmodule → Q) → ℚ) : ∃ D' : (WeierstrassCurveSubmodule → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P : Type) (F : TensorValuation P) (y : WeierstrassCurveSubmodule → P), F.val (labelledTensor D' y) = F.val (labelledTensor D y) := by
  by_cases hD : D = 0
  · refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩, fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q,
      fun P F y => ?_⟩
    rw [hD, F.zero]
    refine le_antisymm ?_ (F.value_nonneg_labelled_tensor _)
    have h := F.finrank_bound (S := fun _ : WeierstrassCurveSubmodule → Q => 1) (T := equalityTensor (A := Unit) univ)
      (IsRationalTensorRestriction.sub' (fun _ _ => ()) fun _ => by simp [equalityTensor]) y
    simpa [F.mv_polynomial_identity] using h
  · obtain ⟨q, hq, hint⟩ := c_ne_nat_abs D
    have hq' : (q : ℚ) ≠ 0 := by positivity
    exact ⟨_, hint, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩

def framePre (m : ℕ) (D : (WeierstrassCurveSubmodule → Q) → ℚ) : (TendstoFinsetSumCondition m → Σ _ : LamDenseIsDenseLamData (2 * m), WeierstrassCurveSubmodule → Q) → ℚ :=
  sumMemSubmodule (X := fun (_ : LamDenseIsDenseLamData (2 * m)) (_ : TendstoFinsetSumCondition m) => WeierstrassCurveSubmodule → Q) fun α => push (target α) D

theorem integral_frame_pre {D : (WeierstrassCurveSubmodule → Q) → ℚ} (h : Integral D) : Integral (framePre m D) :=
  Integral.sum_mem_submodule fun _ => h.push _

theorem frame_pre_ne_zero (hm : 0 < m) {D : (WeierstrassCurveSubmodule → Q) → ℚ} (h : D ≠ 0) : framePre m D ≠ 0 :=
  (MaxCondition.sub_in_proof_of_isomorphic _ fun _ => ⟨0, by omega⟩).finrank_bound.lam_ne_zero (push_ne_zero h _)

theorem polynomial_bound_target_push (F : TensorValuation (TendstoFinsetSumCondition m)) (D : (WeierstrassCurveSubmodule → Q) → ℚ) (α : LamDenseIsDenseLamData (2 * m)) :
    F.val (labelledTensor D (target α)) ≤ F.val (labelledTensor (framePre m D) id) := by
  refine le_trans (le_of_eq ?_) (F.is_empty_or_nonempty_finrank_bound_le _ id α)
  rw [F.push']
  rfl

theorem target_eq_with_lp (hm : 0 < m) (α : LamDenseIsDenseLamData (2 * m)) (l : WeierstrassCurveSubmodule) :
    withLpToLp (target α l) = euclideanSpaceSingleTargetPush l + WithLp.toLp 2 fun i => (α i : ℝ) / m - 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i
  obtain ⟨i', b⟩ := l
  by_cases h : i = i'
  · subst h
    cases b <;> simp [withLpToLp, target, euclideanSpaceSingleTargetPush] <;> field_simp <;> ring
  · simp [withLpToLp, target, euclideanSpaceSingleTargetPush, h]
    field_simp
    ring

end

def liouvilleLiouvilleFlats (m : ℕ) : Finset (TendstoFinsetSumCondition m × TendstoFinsetSumCondition m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (dist_bound_pull_eq_sum m a b, dist_bound_pull_eq_sum m (!a) (!b))}

noncomputable def distTargetPush (e : TendstoFinsetSumCondition m × TendstoFinsetSumCondition m) : ℝ := dist (withLpToLp e.1) (withLpToLp e.2)

theorem dist_pos_target_push (hm : 0 < m) : ∀ e ∈ liouvilleLiouvilleFlats m, 0 < distTargetPush e := by
  intro e he
  refine dist_pos.2 fun h => (mem_filter.1 he).2.1 (funext fun i => Fin.ext ?_)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : (e.1 i : ℝ) / m - 2 = (e.2 i : ℝ) / m - 2 := congrArg (fun p : EuclideanPlane => p i) h
  exact_mod_cast (div_left_inj' hm').1 (sub_left_injective this)

theorem injective_pos (hm : 0 < m) : (liouvilleLiouvilleFlats m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => 0), mem_filter.2 ⟨mem_univ _, fun h => ?_, fun a b h => ?_⟩⟩
  · simpa using congrArg Fin.val (congrFun h 0)
  · have := congrArg Fin.val (congrFun (congrArg Prod.fst h) 0)
    cases a <;> simp [dist_bound_pull_eq_sum] at this
    omega

theorem eval_iff_inv_nonneg (F : TensorValuation (TendstoFinsetSumCondition m)) {s : ℝ} (hs : 0 < s) (h : ∀ e ∈ liouvilleLiouvilleFlats m, F.d e.1 e.2 ≤ s * distTargetPush e) :
    DistBoundDistCondition (F.evalIff s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [TensorValuation.eval_iff_eq_mul, inv_mul_le_iff₀ hs]
  by_cases hp : p = q
  · rw [hp, F.value_eq_zero_algebra_map_identity, dist_self, mul_zero]
  · exact h (p, q) (mem_filter.2 ⟨mem_univ _, hp, hpq⟩)

theorem valuation_identity_sum_le_log (hm : 0 < m) : ∃ c : ℝ, ∀ F : Flat,
    (∀ (Q : Type) [Fintype Q] (D : (WeierstrassCurveSubmodule → Q) → ℚ),
      (F.comapSubmodule withLpToLp).val (labelledTensor (framePre m D) id) ≤ F.val (labelledTensor D euclideanSpaceSingleTargetPush) + c) ∧
    ∀ u : ℝ, 0 ≤ u → (F.comapSubmodule withLpToLp).val (labelledTensor (expLen (liouvilleLiouvilleFlats m) distTargetPush u) id) ≤ u + c := by
  set G : ℝ := ∑ v : TendstoFinsetSumCondition m, dist (withLpToLp (0 : TendstoFinsetSumCondition m)) (withLpToLp v)
  set L : ℝ := ∑ e : TendstoFinsetSumCondition m × TendstoFinsetSumCondition m, distTargetPush e
  have hG : 0 ≤ G := sum_nonneg fun _ _ => dist_nonneg
  have hL : 0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have h1 : 0 ≤ Real.log (Fintype.card (LamDenseIsDenseLamData (2 * m))) := Real.log_natCast_nonneg _
  have h2 : 0 ≤ Real.log #(liouvilleLiouvilleFlats m) := Real.log_natCast_nonneg _
  refine ⟨G * Real.log (Fintype.card (LamDenseIsDenseLamData (2 * m))) + (L + G * Real.log #(liouvilleLiouvilleFlats m)), fun F => ?_⟩
  have hg : (F.comapSubmodule withLpToLp).g (id : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m) ≤ G := by
    simpa [F.d_eq_dist] using (F.comapSubmodule withLpToLp).sum_bound_comap_submodule (id : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m) 0
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · refine ((F.comapSubmodule withLpToLp).log_bound_comap_submodule _ id (F.value_nonneg_labelled_tensor (labelledTensor D euclideanSpaceSingleTargetPush)) fun α => le_of_eq ?_).trans ?_
    · rw [TensorValuation.push', TensorValuation.comap_submodule_identity_comap_submodule,
        ← F.eval_identity_flat_hg (labelledTensor D euclideanSpaceSingleTargetPush) (WithLp.toLp 2 fun i => (α i : ℝ) / m - 1)]
      congr 2
      exact funext fun l => target_eq_with_lp hm α l
    · have := mul_le_mul_of_nonneg_right hg h1
      have := mul_nonneg hG h2
      linarith
  · refine ((F.comapSubmodule withLpToLp).polynomial_exp_len hu hL fun e he => ⟨dist_pos_target_push hm e he, ?_, ?_⟩).trans ?_
    · exact single_le_sum (f := distTargetPush) (fun _ _ => dist_nonneg) (mem_univ e)
    · rw [TensorValuation.comap_submodule_identity_tensor_valuation, F.d_eq_dist]
      rfl
    · have := mul_le_mul_of_nonneg_right hg h2
      have := mul_nonneg hG h1
      linarith

end IntegralPushTheory

end ArithmeticProofFramework
