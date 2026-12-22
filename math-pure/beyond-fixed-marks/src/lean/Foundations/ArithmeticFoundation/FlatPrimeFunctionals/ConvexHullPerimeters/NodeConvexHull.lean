-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.PolynomialDistinct

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsCompactConvexHullConvexHullMinTheory
variable {B Z W V A Z' W' : Type} {X X' : V → Type}

theorem value_ne_zero_node_gt_add {T : FamImpl B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.finrankEqSubmodule n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

theorem value_ne_zero_of_isomorphic {S : FamImpl B Z W V X} {T : FamImpl B Z' W' V X'} (hS : S ≠ 0) (hT : T ≠ 0) : S.kroneckerMapEqTrace T ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hS
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  obtain ⟨z', hz'⟩ := Function.ne_iff.1 hT
  obtain ⟨w', hw'⟩ := Function.ne_iff.1 hz'
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hw'
  exact fun h => mul_ne_zero hx hx'
    (congrFun₃ h (fun b => (z b, z' b)) (fun b => (w b, w' b)) fun v => (x v, x' v))

variable [Fintype B] [DecidableEq B] [Fintype Z]

theorem value_ne_zero_node_convex_hull {T : FamImpl B Z W V X} (h0 : T ≠ 0) :
    ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ T.fderivEqMul u θ ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  refine ⟨fun b _ => w b, fun b z' => if z' = z b then 1 else 0, fun b z' => ?_, fun h => hw ?_⟩
  · by_cases e : z' = z b <;> simp [e]
  · funext x
    simpa [FamImpl.fderivEqMul, Fintype.prod_boole, ← funext_iff] using congrFun h x

def zModNodeConvexHull (X : V → Type) (Z W A : Type) (n : ℕ) : ∀ p, (Fin n → SetoidMembership X (fun _ : A => Z × W) p) →
    SetoidMembership (fun v => Fin n → X v) (fun _ : A => (Fin n → Z) × (Fin n → W)) p
  | .inl _, x => x
  | .inr _, x => (fun i => (x i).1, fun i => (x i).2)

variable [Fintype W]

theorem node_identity_node_convex_hull (T : FamImpl B Z W V X) (node : A → B) (n : ℕ) (x : ∀ p, Fin n → SetoidMembership X (fun _ : A => Z × W) p) :
    tensorPower n (T.inrNode node) x = (T.finrankEqSubmodule n).inrNode node fun p => zModNodeConvexHull X Z W A n p (x p) := by
  classical
  simp only [tensorPower, FamImpl.inrNode]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h a => ?_, fun h i a => ?_⟩
  · exact Prod.ext (funext fun i => congrArg Prod.fst (h i a)) (funext fun i => congrArg Prod.snd (h i a))
  · exact Prod.ext (congrFun (congrArg Prod.fst (h a)) i) (congrFun (congrArg Prod.snd (h a)) i)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem polynomial_bound_node_convex_hull (F : Flat) (T : FamImpl B Z W V X) (node : A → B) (n : ℕ) (y : V ⊕ A → EuclideanPlane) :
    n * F.val (labelledTensor (T.inrNode node) y) ≤ F.val (labelledTensor ((T.finrankEqSubmodule n).inrNode node) y) :=
  F.pow (T.inrNode node) y n ▸ F.finrank_bound (IsRationalTensorRestriction.sub' (zModNodeConvexHull X Z W A n) (node_identity_node_convex_hull T node n)) y

section expIdentityMemSubmoduleZMod
variable {D : NodePosSigmaData B} {ε γ₀ : ℝ}

omit [Fintype B] [DecidableEq B] in
theorem to_finite_image (D : NodePosSigmaData B) (b : B) : (D.valuationIdentityLength b).Finite := (Set.toFinite _).image _

omit [Fintype B] [DecidableEq B] in
theorem pos_node_node_convex_hull (D : NodePosSigmaData B) (t : D.J → ℝ) (b : B) : (D.posNode t b).Finite :=
  ((Set.toFinite _).image _).union ((Set.toFinite _).image _)

omit [Fintype B] in
theorem is_left_identity (hD : D.ValuationCondition ε γ₀) (b : B) : (D.valuationIdentityLength b).Nonempty :=
  let ⟨a, ha⟩ := hD.g_eq_inl b
  ⟨_, a, ha, rfl⟩

omit [Fintype B] in
theorem pos_node_convex_hull_perimeters (hD : D.ValuationCondition ε γ₀) (hγ : 0 < γ₀) (t : D.J → ℝ) (b : B) : (D.posNode t b).Nonempty := by
  obtain ⟨a, ha⟩ := hD.g_eq_inl b
  rcases hc : D.optionInProof a with _ | i
  · exact ⟨_, .inl ⟨a, ⟨ha, hc⟩, rfl⟩⟩
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.hLeNodeConvexHull i)).ne'
  refine ⟨_, .inr ⟨j, ?_, rfl⟩⟩
  exact (hD.hNodeIdentity _ _ (hD.hOptionIdentity j)).trans <| (mem_filter.1 hj).2 ▸ (hD.hNodeIdentity a i hc).symm.trans ha

omit [Fintype B] in
theorem pos_node_subset_convex_hull (hD : D.ValuationCondition ε γ₀) {t : D.J → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (b : B) :
    D.posNode t b ⊆ convexHull ℝ (D.valuationIdentityLength b) := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl, rfl⟩)
  · exact subset_convexHull ℝ _ ⟨a, ha.1, rfl⟩
  · have hk : D.pos (D.submatrixEqMul j) ∈ D.valuationIdentityLength (D.nodeDist j) := ⟨_, rfl, rfl⟩
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hk) (hD.r_membership j) (ht j)

omit [Fintype B] [DecidableEq B] in
theorem convex_hull_inclusion {R : Set EuclideanPlane} {K S : B → Set EuclideanPlane} (hK : IsCompactConvexCondition R K) (hfin : ∀ b, (S b).Finite)
    (hNeInProof : ∀ b, (S b).Nonempty) (hS : ∀ b, S b ⊆ K b) :
    IsCompactConvexCondition R (fun b => convexHull ℝ (S b)) ∧ ∀ b, convexHull ℝ (S b) ⊆ K b :=
  have hsub := fun b => convexHull_min (hS b) (hK b).2.2.1
  ⟨fun b => ⟨(hNeInProof b).convexHull, (hfin b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
    (hsub b).trans (hK b).2.2.2⟩, hsub⟩

omit [Fintype B] [DecidableEq V] in
theorem flat_bound_node_convex_hull (hD : D.ValuationCondition ε γ₀) {y : V → EuclideanPlane} (hR : ∀ b, D.valuationIdentityLength b ⊆ zModGtAdd y) :
    Flat.vleft (D.elimPosSignElimination y) ≤ Flat.vleft y := by
  refine vleft_bound _ _ ?_
  rintro (v | a | j | j)
  · exact (subsetConvexHull y v).2
  · exact hR _ ⟨a, rfl, rfl⟩
  · exact hR _ ⟨D.submatrixEqMul j, rfl, rfl⟩
  · exact convexHull_min (hR _) (convex_convexHull ℝ _) (hD.r_membership j)

end expIdentityMemSubmoduleZMod

end ArithmeticProofFramework.FlatRealization.IsCompactConvexHullConvexHullMinTheory
