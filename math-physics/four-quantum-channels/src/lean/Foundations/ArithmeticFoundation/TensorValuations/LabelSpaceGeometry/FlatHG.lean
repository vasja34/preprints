-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.EvalLePow
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.TensorValuationSpec
public import ArithmeticFoundation.TensorValuations.LabelledTensors.MulLeAdd
import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ExistsBetweenMulPos

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem TensorValuation.exists_flat_flat_hg {P : Type} (G : TensorValuation P) (ι : EuclideanPlane → P) (H : Set EuclideanPlane) (hH : Convex ℝ H) (c : EuclideanPlane) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.IsPositivelyHomogeneous ∧ (∀ O, G.DistLeAdd O → F.DistLeAdd O) ∧
      ∀ x : LabelledTensor EuclideanPlane, (∀ v, c + x.y v ∈ H) → F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } :=
  AddSmulMemDistAddLeftTheory.comap_submodule_bound_convex G hH hc hι

private theorem tendsto_continuous_le {f : EuclideanPlane → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ} (hB : ∀ p, f p ≤ B)
    (a b : EuclideanPlane) : f a ≤ f b := by
  have hlim : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have h := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b))) (sub_nonneg.2 hr.2) hr.1.le (sub_add_cancel ..)
  rw [smul_add, smul_inv_smul₀ hr.1.ne', show (1 - r) • b + (r • b + (a - b)) = a by module] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB _) hr.1.le))

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr; exact TensorValuation.ext h

theorem polynomial_gt (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → EuclideanPlane => F.val (labelledTensor T y) := by
  refine ⟨convex_univ, fun y _ y' _ a r ha hr completionEqZero => ?_⟩
  obtain rfl : a = 1 - r := eq_sub_of_add_eq completionEqZero
  refine F.eval_le_pow T y y' _ ⟨hr, sub_nonneg.1 ha⟩ fun v => ?_
  rw [F.d_eq_dist, F.d_eq_dist, F.d_eq_dist, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show y v - ((1 - r) • y v + r • y' v) = r • (y v - y' v) by module,
    show (1 - r) • y v + r • y' v - y' v = (1 - r) • (y v - y' v) by module, norm_smul, norm_smul,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg ha]
  exact ⟨rfl, rfl⟩

theorem eval_identity_flat_hg (x : LabelledTensor EuclideanPlane) (c : EuclideanPlane) : F.val { x with y := fun v => x.y v + c } = F.val x := by
  have hconv : ConvexOn ℝ Set.univ fun c : EuclideanPlane => F.val (labelledTensor x.T fun v => x.y v + c) :=
    ⟨convex_univ, fun p _ q _ a r ha hr completionEqZero => by
      have h := (F.polynomial_gt x.T).2 (Set.mem_univ fun v => x.y v + p) (Set.mem_univ fun v => x.y v + q) ha hr completionEqZero
      have hy : (a • fun v => x.y v + p) + (r • fun v => x.y v + q) = fun v => x.y v + (a • p + r • q) := by
        obtain rfl : a = 1 - r := eq_sub_of_add_eq completionEqZero
        funext v
        simp only [Pi.add_apply, Pi.smul_apply]
        module
      rwa [hy] at h⟩
  have hbdd : ∀ c : EuclideanPlane, F.val (labelledTensor x.T fun v => x.y v + c) ≤ (∑ v, ‖x.y v‖) * x.logCardLabelledTensor := fun c =>
    F.mul_bound_in_proof_comap_submodule (x := labelledTensor x.T fun v => x.y v + c) x.univ_mem_univ c (sum_nonneg fun _ _ => norm_nonneg _) fun v => by
      rw [F.d_eq_dist, dist_comm, dist_add_self_left]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  simpa using le_antisymm (tendsto_continuous_le hconv hbdd c 0) (tendsto_continuous_le hconv hbdd 0 c)

theorem continuous_gt_flat_hg (x : LabelledTensor EuclideanPlane) : Continuous fun G : Flat => G.val x :=
  (continuous_apply x).comp continuous_induced_dom

theorem compact_space_flat : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hF, -⟩ := TensorValuation.exists_tendsto_filter 𝒰 (fun G : Flat => G.toTensorValuation) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.d_eq_dist p q).le⟩
  have hDistIdentityExistsBetweenMulPos : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (TensorValuation.tendsto_gt_label_space_geometry hF p q) (tendsto_const_nhds.congr fun G => (G.d_eq_dist p q).symm)
  refine ⟨⟨F, hDistIdentityExistsBetweenMulPos⟩, Set.mem_univ _, ?_⟩
  rw [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
  exact hF

instance : CompactSpace Flat := compact_space_flat

theorem exists_flat_comap_submodule (f : EuclideanPlane → EuclideanPlane) {c : ℝ} (hc : 0 < c) (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : LabelledTensor EuclideanPlane, c * G.val x = (F.comapSubmodule f).val x) ∧ ∀ O, F.DistLeAdd O → G.DistLeAdd O :=
  ⟨⟨(F.comapSubmodule f).evalIff c⁻¹ (inv_nonneg.2 hc.le), fun p q => by
      rw [TensorValuation.eval_iff_eq_mul, TensorValuation.comap_submodule_identity_tensor_valuation, F.d_eq_dist, hf, inv_mul_cancel_left₀ hc.ne']⟩,
    fun _ => mul_inv_cancel_left₀ hc.ne' _, fun _ hO => TensorValuation.DistLeAdd.eval_iff (TensorValuation.DistLeAdd.comap_submodule hO f) _ (inv_nonneg.2 hc.le)⟩

theorem ideal_identity_flat_hg : ∃ G : Flat, G.IsPositivelyHomogeneous ∧ G.PointwiseLE F.toTensorValuation ∧ ∀ O, F.DistLeAdd O → G.DistLeAdd O := by
  obtain ⟨G, h1, h2, h3⟩ := F.toTensorValuation.exists_flat_flat_hg id Set.univ convex_univ 0 univ_mem fun p _ q _ => F.d_eq_dist p q
  exact ⟨G, h1, fun x => by simpa using h3 x fun _ => trivial, h2⟩

end Flat

theorem is_closed_flat (O : MemConstMaxMaxData) : IsClosed {F : Flat | F.DistLeAdd O} := by
  refine isClosed_of_closure_subset fun F hF V X Y _ _ _ _ S T y hS hT hS0 hT0Impl H => ?_
  have hsub : {G : Flat | G.DistLeAdd O} ⊆ {G | G.val (labelledTensor S y) ≤ G.val (labelledTensor T y)} := fun G hG => hG S T y hS hT hS0 hT0Impl H
  exact closure_minimal hsub (isClosed_le (Flat.continuous_gt_flat_hg _) (Flat.continuous_gt_flat_hg _)) hF

theorem is_closed_flat_flat_hg : IsClosed {F : Flat | F.IsPositivelyHomogeneous} := by
  refine isClosed_of_closure_subset fun F hF x t ht => ?_
  have hsub : {G : Flat | G.IsPositivelyHomogeneous} ⊆ {G | G.val { x with y := fun v => t • x.y v } = t * G.val x} :=
    fun G hG => hG x t ht
  exact closure_minimal hsub (isClosed_eq (Flat.continuous_gt_flat_hg _) ((Flat.continuous_gt_flat_hg x).const_mul t)) hF

private theorem is_closed_flat_label_space_geometry (F : Flat) : IsClosed {G : Flat | G.PointwiseLE F.toTensorValuation} := by
  simp only [TensorValuation.PointwiseLE, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.continuous_gt_flat_hg x) continuous_const

theorem g_eq_f {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.PointwiseLE F.toTensorValuation → G = F := by
  let _ : Preorder Flat := Preorder.lift fun F => OrderDual.toDual F.val
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c hc hchain G₀ hG₀ => by
    have : Nonempty c := ⟨⟨G₀, hG₀⟩⟩
    have hclImpl : ∀ G : c, IsClosed (K ∩ {G' : Flat | G'.PointwiseLE G.1.toTensorValuation}) := fun G => hK.inter (is_closed_flat_label_space_geometry _)
    obtain ⟨B, hB⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun G : c => K ∩ {G' : Flat | G'.PointwiseLE G.1.toTensorValuation})
      (fun G G' : c => by
        obtain ⟨G'', hG'', h₁, h₂⟩ := hchain.directedOn G G.2 G' G'.2
        exact ⟨⟨G'', hG''⟩, fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₁ x)⟩,
          fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₂ x)⟩⟩)
      (fun G => ⟨G.1, hc G.2, fun _ => le_rfl⟩) (fun G => (hclImpl G).isCompact) hclImpl
    rw [Set.mem_iInter] at hB
    exact ⟨B, (hB ⟨G₀, hG₀⟩).1, fun G hG => (hB ⟨G, hG⟩).2⟩) F₀ hF₀
  exact ⟨F, hF.1, fun G hG errFlatHG => Flat.ext (funext fun x => le_antisymm (errFlatHG x) (hF.2 hG errFlatHG x))⟩

private theorem below_in_proof_flat_hg {F G : Flat} (hF : F.IsPositivelyHomogeneous) (hG : G.IsPositivelyHomogeneous)
    (h : ∀ l : LabelledTensor EuclideanPlane, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.PointwiseLE F.toTensorValuation := fun x => by
  have hR : 0 < 1 + ∑ v, ‖x.y v‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ v, ‖x.y v‖)⁻¹ • x.y v } fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_one₀ hR]
    exact (single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [hF x _ (inv_nonneg.2 hR.le), hG x _ (inv_nonneg.2 hR.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hR)

theorem LiouvilleFlatCertificate.sub_bound_flat_hg (C : LiouvilleFlatCertificate) (x : LabelledTensor EuclideanPlane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (LabelledTensor EuclideanPlane)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  let I := {i : List (LabelledTensor EuclideanPlane) × ℝ // (∀ l ∈ i.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < i.2}
  let t : I → Set Flat := fun i => {G | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  have hclImpl : ∀ i, IsClosed (t i) := fun i => by
    simp only [t, Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.continuous_gt_flat_hg l) continuous_const
  have hdir : Directed (· ⊇ ·) t := fun i j =>
    ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2), List.forall_mem_append.2 ⟨i.2.1, j.2.1⟩, lt_min i.2.2 j.2.2⟩,
      fun _ hG l hl => (hG l (List.mem_append_left _ hl)).trans (add_le_add le_rfl (min_le_left ..)),
      fun _ hG l hl => (hG l (List.mem_append_right _ hl)).trans (add_le_add le_rfl (min_le_right ..))⟩
  have hUnivGtGood : IsClosed (C.K ∩ {G | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.continuous_gt_flat_hg x) continuous_const)
  obtain ⟨i, hi⟩ := hUnivGtGood.isCompact.elim_directed_family_closed t hclImpl (Set.disjoint_left.2 fun G hG evalRingHomFlatHG => by
    obtain rfl := C.minimal G hG.1 (below_in_proof_flat_hg (C.homogeneous _ C.mem) (C.homogeneous G hG.1) fun l hl =>
      le_of_forall_pos_le_add fun δ hδ =>
        Set.mem_iInter.1 evalRingHomFlatHG ⟨([l], δ), List.forall_mem_singleton.2 hl, hδ⟩ l (List.mem_singleton_self l))
    exact (sub_lt_self _ hε).not_ge hG.2) hdir
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => le_of_not_ge fun hx => Set.disjoint_left.1 hi ⟨hG, hx⟩ h⟩

end ArithmeticProofFramework
