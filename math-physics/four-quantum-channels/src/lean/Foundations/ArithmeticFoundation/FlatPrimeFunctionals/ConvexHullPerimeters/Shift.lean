-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.Polynomial
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.SchemeAt

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory

variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : NodePosSigmaData B} {ε γ₀ G : ℝ} {R : Set EuclideanPlane}

def elimPos (D : NodePosSigmaData B) (t : D.J → ℝ) : OptionCarrier D → EuclideanPlane := Sum.elim (fun a => D.pos a) fun j => D.filterDyadicCycleApproximation j (t j)

theorem reduce_order_eq_pos_node (t : D.J → ℝ) (b : B) : reduceOrder (elimNode D) (elimPos D t) b = D.posNode t b := by
  ext p
  simp [reduceOrder, NodePosSigmaData.posNode, elimNode, elimPos, and_assoc]

theorem pos_node_eq_flat (t : D.J → ℝ) (b : B) : sinInProof (D.posNode t b) = Flat.vleft fun h : {h // elimNode D h = b} => elimPos D t h := by
  rw [vleft_eq_range, ← reduce_order_eq_pos_node, reduceOrder, Set.image_eq_range]
  rfl

theorem surjective_elim_node (hD : D.ValuationCondition ε γ₀) (hγ : 0 < γ₀) : Function.Surjective (elimNode D) := fun b => by
  obtain ⟨a, rfl⟩ := hD.g_eq_inl b
  rcases hc : D.optionInProof a with _ | i
  · exact ⟨.inl ⟨a, hc⟩, rfl⟩
  · obtain ⟨j, hj⟩ := nonempty_of_sum_ne_zero (hγ.trans_le (hD.hLeNodeConvexHull i)).ne'
    refine ⟨.inr j, (hD.hNodeIdentity _ _ (hD.hOptionIdentity j)).trans ?_⟩
    rw [(mem_filter.1 hj).2, hD.hNodeIdentity a i hc]

section mem
variable (hD : D.ValuationCondition ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.valuationIdentityLength b ⊆ R)

include hR in
theorem pos_mem_r (a : D.A) : D.pos a ∈ R := hR (D.node a) ⟨a, rfl, rfl⟩

include hD hc hR in
theorem r_membership (j : D.J) : D.normEqCastGt j ∈ R := convexHull_min (hR _) hc (hD.r_membership j)

include hD hc hR in
theorem elim_pos_mem_r (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, elimPos D (fun j => t j) h ∈ R
  | .inl a => pos_mem_r hR a
  | .inr j => hc.lineMap_mem (pos_mem_r hR _) (r_membership hD hc hR j) (t j).2

def elimPosShift (t : D.J → Set.Icc (0 : ℝ) 1) (h : OptionCarrier D) : R := ⟨elimPos D (fun j => t j) h, elim_pos_mem_r hD hc hR t h⟩

def integralIdentityCoeffIdentity (ψ : FamNodeData R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // elimNode D h = b} => elimPosShift hD hc hR t h) - sinInProof (D.posNode (fun j => t j) b)

end mem

def posNodeShift (D : NodePosSigmaData B) (t : D.J → ℝ) : ℝ := ∑ b, (sinInProof (D.valuationIdentityLength b) - sinInProof (D.posNode t b))

def shift (D : NodePosSigmaData B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (elimPos D t h) (elimPos D t' h)

theorem shift_nonneg (t t' : D.J → ℝ) : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg

theorem continuous_gt_shift_shift (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finsetSum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact (AffineMap.lineMap_continuous).comp (continuous_apply j)

theorem shift_eq_zero_shift (t : D.J → ℝ) : shift D t t = 0 := by simp [shift]

theorem pos_node_shift (t t' : D.J → ℝ) (b : B) :
    |sinInProof (D.posNode t b) - sinInProof (D.posNode t' b)| ≤ Real.pi * shift D t t' := by
  have h : ∀ h, dist (elimPos D t h) (elimPos D t' h) ≤ shift D t t' := fun h =>
    single_le_sum (f := fun h => dist (elimPos D t h) (elimPos D t' h)) (fun _ _ => dist_nonneg) (mem_univ h)
  rw [pos_node_eq_flat, pos_node_eq_flat, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨vleft_bound_exists_flat _ _ (shift_nonneg t t') fun v => h v,
    vleft_bound_exists_flat _ _ (shift_nonneg t t') fun v => dist_comm (elimPos D t v) _ ▸ h v⟩

theorem pos_node_gt (b : B) : Continuous fun t : D.J → ℝ => sinInProof (D.posNode t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => pos_node_shift t t' b) ?_
  simpa [shift_eq_zero_shift] using ((continuous_gt_shift_shift t').tendsto t').const_mul Real.pi

theorem continuous_pos_node : Continuous (posNodeShift D) :=
  continuous_finsetSum _ fun b _ => continuous_const.sub (pos_node_gt b)

theorem pos_node_le_sum (t : D.J → ℝ) : posNodeShift D t ≤ ∑ b, sinInProof (D.valuationIdentityLength b) :=
  sum_le_sum fun b _ => sub_le_self _ (pos_node_eq_flat t b ▸ vleft_nonneg _)

variable (F : Flat) (hD : D.ValuationCondition ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.valuationIdentityLength b ⊆ R)

theorem comap_submodule_subtype {ψ : FamNodeData R B G} (hψ : ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id) :
    ψ.StrictDerivationCondition (F.toTensorValuation.comapSubmodule Subtype.val) id id := fun T y => hψ T y

theorem value_nonneg_shift (hγ : 0 < γ₀) {ψ : FamNodeData R B G} (hψ : ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ integralIdentityCoeffIdentity hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := surjective_elim_node hD hγ b
  have : Nonempty {h // elimNode D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.pos_bound_tensor_valuation (comap_submodule_subtype F hψ) b fun h : {h // elimNode D h = b} => elimPosShift hD hc hR t h
  rw [TensorValuation.comap_submodule_identity_label_space_geometry, F.vleft_identity] at h1
  rw [integralIdentityCoeffIdentity, pos_node_eq_flat, sub_nonneg]
  exact h1

theorem elim_node_bound (hG : 0 < G) {ψ : FamNodeData R B G} (hψ : ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // elimNode D h = b} => elimPosShift hD hc hR t' h) ≤
      (ψ.I b fun h : {h // elimNode D h = b} => elimPosShift hD hc hR t h) + shift D (fun j => t j) fun j => t' j := by
  refine (ψ.pos_bound_reduce_order hG (comap_submodule_subtype F hψ) b _ _).trans (add_le_add le_rfl ?_)
  simp only [TensorValuation.comap_submodule_identity_tensor_valuation, F.d_eq_dist]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (elimNode D · = b) univ)
    fun _ _ _ => dist_nonneg)
  exact (sum_subtype _ (by simp) fun h => dist (elimPos D (fun j => t j) h) (elimPos D (fun j => t' j) h)).symm

theorem add_eq_sym (hγ : 0 < γ₀) (hG : 0 < G) (T : FamImpl B Z W V X) (y : V → R) {κ e₀ η : ℝ} (hκ : 0 ≤ κ)
    (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : FamNodeData R B G),
      IntegralIdentityLogCondition F (fun b => convexHull ℝ (D.posNode (fun j => t j) b)) ψ → e₀ + κ * posNodeShift D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : FamNodeData R B G), ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id →
      e₀ - η + κ * posNodeShift D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, integralIdentityCoeffIdentity hD hc hR ψ t b := by
  by_contra hcon
  push Not at hcon
  choose t ψ hψ hlt using hcon
  let 𝒰 : Ultrafilter ℕ := .of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ψ', hψ'⟩ := FamNodeData.exists_lim_sig hG 𝒰 ψ
  obtain ⟨t', -, ht'⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map t) (by simp)
  have ht : Tendsto (fun n j => (t n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp ht'
  have fIdentity : ψ'.StrictDerivationCondition F.toTensorValuation Subtype.val id := fun S y' =>
    tendsto_nhds_unique (hψ' _ _) (tendsto_const_nhds.congr fun n => (hψ n S y').symm)
  have hnn := fun n => value_nonneg_shift F hD hc hR hγ (hψ n) (t n)
  have finsuppSingleRestrict : ∀ b, Tendsto (fun n => integralIdentityCoeffIdentity hD hc hR (ψ n) (t n) b) 𝒰 (𝓝 0) := fun b => by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (e₀ + κ * ∑ b, sinInProof (D.valuationIdentityLength b))).mono_left h𝒰
    refine squeeze_zero' (Eventually.of_forall fun n => hnn n b) (h𝒰 ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := single_le_sum (fun b _ => hnn n b) (mem_univ b)
    have h2 := mul_le_mul_of_nonneg_left (pos_node_le_sum (D := D) fun j => t n j) hκ
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    linarith [hlt n, (ψ n).value_nonneg_labelled_tensor T y]
  have hI : ∀ b, (ψ'.I b fun h : {h // elimNode D h = b} => elimPosShift hD hc hR t' h) ≤
      sinInProof (D.posNode (fun j => t' j) b) := fun b => by
    have h1 := ((finsuppSingleRestrict b).add (((pos_node_gt b).tendsto _).comp ht)).add
      (((continuous_gt_shift_shift fun j => (t' j : ℝ)).tendsto _).comp ht)
    rw [shift_eq_zero_shift, zero_add, add_zero] at h1
    refine le_of_tendsto_of_tendsto' ((hψ' _ _).div_const _) h1 fun n => ?_
    have h2 := elim_node_bound F hD hc hR hG (hψ n) (t n) t' b
    simp only [integralIdentityCoeffIdentity, Function.comp, sub_add_cancel]
    exact h2
  have hadm := convex_hull_gt F hG fIdentity (surjective_elim_node hD hγ) (elimPosShift hD hc hR t') fun b =>
    (hI b).trans_eq (congrArg sinInProof (reduce_order_eq_pos_node _ b).symm)
  have hReduceOrderEqRange : ∀ b, reduceOrder (elimNode D) (Subtype.val ∘ elimPosShift hD hc hR t') b = D.posNode (fun j => t' j) b :=
    reduce_order_eq_pos_node _
  simp only [hReduceOrderEqRange] at hadm
  have hle : ψ'.val T y ≤ e₀ - η + κ * posNodeShift D fun j => t' j := by
    refine le_of_tendsto_of_tendsto' (hψ' T y)
      ((((continuous_pos_node.tendsto _).comp ht).const_mul κ).const_add _) fun n => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sum_nonneg fun b (_ : b ∈ univ) => hnn n b)
    simp only [Function.comp]
    linarith [hlt n]
  linarith [h t' ψ' hadm]

end ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory
