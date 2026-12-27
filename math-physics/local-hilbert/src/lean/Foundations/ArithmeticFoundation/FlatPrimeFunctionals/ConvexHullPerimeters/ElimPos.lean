-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.Shift
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ToFunInvFun
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.LogPos

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory

variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : NodePosSigmaData B} {ε γ₀ G : ℝ} {R : Set EuclideanPlane}
  (F : Flat) (hD : D.ValuationCondition ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.valuationIdentityLength b ⊆ R)

def elimPosConvexHullPerimeters (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, pos_mem_r hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.submatrixEqMul j), pos_mem_r hR _⟩) fun j => ⟨D.normEqCastGt j, r_membership hD hc hR j⟩))

theorem subtype_identity_elim_pos (y : V → R) : Subtype.val ∘ elimPosConvexHullPerimeters hD hc hR y = D.elimPosSignElimination (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem comap_submodule_le_elim_node (hG : 0 < G) (ψ : FamNodeData (R ⊕ D.J) B G) {F' : TensorValuation (R ⊕ D.J)} (hF' : ψ.StrictDerivationCondition F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.comapSubmodule .inl).I b fun h : {h // elimNode D h = b} => elimPosShift hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // elimNode D h = b} => Sum.map (elimPosConvexHullPerimeters hD hc hR y) id (hparImpl D h)) +
        ∑ j, F'.d (.inr j) (.inl (elimPosShift hD hc hR t (.inr j))) := by
  refine (sum_le_sum fun b _ => ψ.pos_bound_reduce_order hG hF' b
    (fun h : {h // elimNode D h = b} => Sum.map (elimPosConvexHullPerimeters hD hc hR y) id (hparImpl D h)) _).trans (le_of_eq ?_)
  rw [sum_add_distrib, add_right_inj]
  refine (Fintype.sum_fiberwise (elimNode D) fun h =>
    F'.d (Sum.map (elimPosConvexHullPerimeters hD hc hR y) id (hparImpl D h)) (.inl (elimPosShift hD hc hR t h))).trans ?_
  rw [Fintype.sum_sum_type, sum_eq_zero, zero_add]
  · rfl
  · exact fun a _ => F'.value_eq_zero_algebra_map_identity _

include hD in
theorem pos_node_le_sum_elim_pos (t : D.J → Set.Icc (0 : ℝ) 1) : posNodeShift D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [← sum_fiberwise univ D.nodeDist]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {FrameCondition TrdegOverCondition : Type} {Dc : D.J → Type} [Fintype FrameCondition] [Nonempty FrameCondition] [Fintype TrdegOverCondition] [Nonempty TrdegOverCondition]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem icc_le_scheme_at (hG : 0 < G) {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (hlam : Real.log (Fintype.card FrameCondition) = lam) (hM : Real.log (Fintype.card TrdegOverCondition) = M) (hκ : κ ≤ lam) (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.lengthInProof j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (lamElimPos : ∀ j, ρ + lam * (D.lengthInProof j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : FamNodeData (R ⊕ D.J) B G) (hψ : ψ.StrictDerivationCondition F.toTensorValuation Subtype.val Sum.inl) : ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, sinInProof (D.valuationIdentityLength b) + M * ∑ j, D.lengthInProof j +
        ((ψ.comapSubmodule .inl).val T y + lam * ∑ b, integralIdentityCoeffIdentity hD hc hR (ψ.comapSubmodule .inl) t b) - κ * posNodeShift D (fun j => t j) -
        ρ * ∑ j, (D.lengthInProof j + lam) ≤ ψ.val (schemeAt D FrameCondition TrdegOverCondition Dc T) (Sum.map (elimPosConvexHullPerimeters hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.log_identity_matrix hG
  have hLamNonnegElimPos : 0 ≤ lam := hlam ▸ Real.log_natCast_nonneg _
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : EuclideanPlane) q := fun p q => by
    have hvalImpl : F'.comapSubmodule Sum.inl = F.toTensorValuation.comapSubmodule Subtype.val :=
      TensorValuation.ext (funext fun x => (hF' x.T (Sum.inl ∘ x.y)).symm.trans (hψ x.T x.y))
    rw [← TensorValuation.comap_submodule_identity_tensor_valuation, hvalImpl, TensorValuation.comap_submodule_identity_tensor_valuation, F.d_eq_dist]
  have pairElimPos : ∀ j, ∃ t : Set.Icc (0 : ℝ) 1,
      M * D.lengthInProof j + t * ((lam - κ) * D.γ j) - (ρ * D.lengthInProof j + lam * ρ) +
        lam * F'.d (.inr j) (.inl (elimPosShift hD hc hR (fun _ => t) (.inr j))) ≤
      F'.d (.inl (elimPosConvexHullPerimeters hD hc hR y (.inr (.inr (.inl j))))) (.inr j) * Real.log (Fintype.card (Dc j)) +
        F'.d (.inr j) (.inl (elimPosConvexHullPerimeters hD hc hR y (.inr (.inr (.inr j))))) * M := fun j => by
    refine algebra_map_eq_matrix_dependent F' _ _ _ (fun t => .inl (elimPosShift hD hc hR (fun _ => t) (.inr j))) (hD.valuePosElimPos j) (hd _ _)
      (fun t => ?_) hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.hValueNonnegElimPos j)) hρ.le hLamNonnegElimPos (lamElimPos j)
    rw [hd, hd]
    refine ⟨(dist_left_lineMap _ _ _).trans ?_, (dist_lineMap_right _ _ _).trans ?_⟩
    · rw [Real.norm_of_nonneg t.2.1]
      rfl
    · rw [Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      rfl
  choose t ht using pairElimPos
  refine ⟨t, le_trans ?_ (inl_le_scheme_at D FrameCondition TrdegOverCondition Dc hG ψ hF' h0 _)⟩
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have h2 := mul_le_mul_of_nonneg_left (comap_submodule_le_elim_node hD hc hR hG ψ hF' y t) hLamNonnegElimPos
  have h3 := mul_le_mul_of_nonneg_left (pos_node_le_sum_elim_pos hD t) (sub_nonneg.2 hκ)
  have e1 : ∑ j, (M * D.lengthInProof j + t j * ((lam - κ) * D.γ j) - (ρ * D.lengthInProof j + lam * ρ) +
      lam * F'.d (.inr j) (.inl (elimPosShift hD hc hR (fun _ => t j) (.inr j)))) =
      M * ∑ j, D.lengthInProof j + (lam - κ) * ∑ j, t j * D.γ j - ρ * ∑ j, (D.lengthInProof j + lam) +
        lam * ∑ j, F'.d (.inr j) (.inl (elimPosShift hD hc hR t (.inr j))) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show elimPosShift hD hc hR (fun _ => t j) (.inr j) = elimPosShift hD hc hR t (.inr j) from rfl]
    ring
  have e2 : (ψ.comapSubmodule .inl).val T y = ψ.val T fun v => Sum.map (elimPosConvexHullPerimeters hD hc hR y) id (.inl (.inl v)) := rfl
  rw [e1] at h1
  simp only [integralIdentityCoeffIdentity, posNodeShift, sum_sub_distrib] at h3 ⊢
  rw [hlam, hM, e2]
  simp only [Sum.map_inl, Sum.map_inr, id] at h1 h2 ⊢
  linarith

theorem log_strict_bound_elim_pos (hD : D.ValuationCondition ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.lengthInProof j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧ ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.lengthInProof j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.lengthInProof j := by
  have differentiableOnEqExp := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := eventually_all.2 fun j => differentiableOnEqExp.eventually_ge_atTop (ρ + lam * (D.lengthInProof j / (4 * ρ) + 1 / 2))
  obtain ⟨m, hm0, hm1, hm2Impl⟩ := ((eventually_gt_atTop 0).and (h1.and (log_pos_convex_hull_perimeters hρ))).exists
  choose d hd using fun j => hm2Impl ((lam - κ) * D.γ j / D.lengthInProof j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.hValueNonnegElimPos j)) (hD.valuePosElimPos j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section inl_gt_eq_to_x
variable {n : ℕ} (u : B → (Fin n → Z × FrameCondition) → Fin n → W) (θ : B → (Fin n → Z × FrameCondition) → ℚ)
  (φ : D.J → (∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p) → ℚ) (x₀ : ∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p)

private theorem card_identity_target_le_log (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem update_inr_eq_log : ∑ b, (updateInr u θ φ x₀).sumSmallGt b =
    n * (Real.log (Fintype.card FrameCondition) * ∑ b, sinInProof (D.valuationIdentityLength b) + Real.log (Fintype.card TrdegOverCondition) * ∑ j, D.lengthInProof j) := by
  have h1 : Real.log (Fintype.card (updateInr u θ φ x₀).FrameCondition) = n * Real.log (Fintype.card FrameCondition) := card_identity_target_le_log ..
  have h2 : Real.log (Fintype.card (updateInr u θ φ x₀).TrdegOverCondition) = n * Real.log (Fintype.card TrdegOverCondition) := card_identity_target_le_log ..
  simp only [SignTypeValCondition.sumSmallGt, h1, h2, sum_add_distrib, ← mul_sum, sum_fiberwise]
  ring

theorem mul_le_update_inr (hD : D.ValuationCondition ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card TrdegOverCondition) + (Real.log (Fintype.card FrameCondition) - κ) * D.γ j / D.lengthInProof j) (i : D.C) :
    κ * n * D.filterAffineMap i ≤ (updateInr u θ φ x₀).evalNeTop i := by
  have h1 : Real.log (Fintype.card (updateInr u θ φ x₀).FrameCondition) = n * Real.log (Fintype.card FrameCondition) := card_identity_target_le_log ..
  have h2 : Real.log (Fintype.card (updateInr u θ φ x₀).TrdegOverCondition) = n * Real.log (Fintype.card TrdegOverCondition) := card_identity_target_le_log ..
  have h3 : ∀ j, Real.log (Fintype.card ((updateInr u θ φ x₀).Dc j)) = n * Real.log (Fintype.card (Dc j)) :=
    fun j => card_identity_target_le_log ..
  simp only [SignTypeValCondition.evalNeTop, h1, h2, h3, NodePosSigmaData.filterAffineMap, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h4 := mul_le_mul_of_nonneg_left (ha j) (hD.valuePosElimPos j).le
  rw [mul_add, mul_div_cancel₀ _ (hD.valuePosElimPos j).ne'] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end inl_gt_eq_to_x

theorem subtype_le_flat (y : V → EuclideanPlane) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → zModGtAdd y) :
    F.g (Subtype.val ∘ y') ≤ Flat.vleft y := by
  rcases isEmpty_or_nonempty V' with h | h
  · rw [TensorValuation.g, F.const _ _ fun u => h.elim u, zero_div]
    exact vleft_nonneg y
  · exact (F.vleft_bound_vleft_identity _).trans (vleft_bound _ _ fun v => (y' v).2)

theorem polynomial_distinct_elim_pos {T : FamImpl B Z W V X} {y : V → EuclideanPlane} (h0 : T ≠ 0) (hy : 0 < Flat.vleft y) (hD : D.ValuationCondition ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.valuationIdentityLength b ⊆ zModGtAdd y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : FamNodeData (zModGtAdd y) B (Flat.vleft y)),
      IntegralIdentityLogCondition F (fun b => convexHull ℝ (D.posNode (fun j => t j) b)) ψ →
        e₀ + κ * posNodeShift D (fun j => t j) ≤ ψ.val T (subsetConvexHull y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : SignTypeValCondition D (Fin n → Z) (Fin n → W), t.recInProof (T.finrankEqSubmodule n) ≠ 0 ∧ (∀ i, κ * n * D.filterAffineMap i ≤ t.evalNeTop i) ∧
      ∑ b, t.sumSmallGt b + n * (e₀ - ε') ≤ F.val (labelledTensor (t.recInProof (T.finrankEqSubmodule n)) (D.elimPosSignElimination y)) := by
  have hc : Convex ℝ (zModGtAdd y) := convex_convexHull _ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    have := not_nonempty_iff.1 hV
    exact hy.ne' ((vleft_identity_exists_flat y (fun _ : V => 0) (by simp only [Set.range_eq_empty])).trans (vleft_eq_zero 0))
  obtain ⟨l₀, hl₀⟩ := add_eq_sym F hD hc hR hγ hy T (subsetConvexHull y) hκ (by positivity : 0 < ε' / 3) h
  have differentiableOnEqExp := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨l, hAlgebraMapNeZero, hl1Impl, hl2Impl⟩ :=
    ((eventually_gt_atTop 0).and ((differentiableOnEqExp.eventually_ge_atTop κ).and (differentiableOnEqExp.eventually_ge_atTop l₀))).exists
  replace hl1Impl : κ ≤ Real.log l := hl1Impl
  replace hl2Impl : l₀ ≤ Real.log l := hl2Impl
  have hsum : 0 ≤ ∑ j, (D.lengthInProof j + Real.log l) :=
    sum_nonneg fun j _ => add_nonneg (hD.valuePosElimPos j).le (Real.log_natCast_nonneg l)
  obtain ⟨ρ, hρ, hLogElimPos⟩ : ∃ ρ > 0, ρ * ∑ j, (D.lengthInProof j + Real.log l) ≤ ε' / 3 := by
    refine ⟨ε' / 3 / (∑ j, (D.lengthInProof j + Real.log l) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m, hm0, hm, d, hd⟩ := log_strict_bound_elim_pos hD hl1Impl hρ
  have : NeZero l := ⟨hAlgebraMapNeZero.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : ∀ j, NeZero (d j) := fun j => ⟨(hd j).1.ne'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, hle⟩ := inl_le_s F.toTensorValuation Subtype.val hy (subtype_le_flat F y) (subsetConvexHull y v₀)
    (scheme_at_ne_zero D (Fin l) (Fin m) (fun j => Fin (d j)) h0) (Sum.map (elimPosConvexHullPerimeters hD hc hR (subsetConvexHull y)) id)
    (Real.log l * ∑ b, sinInProof (D.valuationIdentityLength b) + Real.log m * ∑ j, D.lengthInProof j + (e₀ - ε')) fun n u θ φ hn hφ hNeInProof => by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hNeInProof
      have heq := scheme_at_eq_update_inr T (elimPosConvexHullPerimeters hD hc hR (subsetConvexHull y)) u θ hφ x₀
      have hact : (updateInr u θ φ x₀).recInProof (T.finrankEqSubmodule n) ≠ 0 := fun h => hx₀ (by rw [heq, h]; rfl)
      have h1 := hcon n hn _ hact (mul_le_update_inr u θ φ x₀ hD fun j => by simpa using (hd j).2.2)
      refine (F.toTensorValuation.value_nonneg_ne_iff_le Sum.inl _ _ (fun _ _ => 1) (inlUpdateInr u θ φ x₀)
        (fun z => by rw [prod_const_one, one_mul, heq]) _).trans ?_
      rw [update_inr_eq_log, Fintype.card_fin, Fintype.card_fin, ← mul_add] at h1
      have hplImpl := subtype_identity_elim_pos hD hc hR (subsetConvexHull y)
      exact (congrArg (fun p => F.val (labelledTensor _ p)) hplImpl).trans_le h1.le
  obtain ⟨t, ht⟩ := icc_le_scheme_at F hD hc hR (FrameCondition := Fin l) (TrdegOverCondition := Fin m) (Dc := fun j => Fin (d j)) hy h0
    (subsetConvexHull y) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) hl1Impl hρ
    (fun j => by simpa using (hd j).2.1) hm ψ hψ
  have hψ' : (ψ.comapSubmodule Sum.inl).StrictDerivationCondition F.toTensorValuation Subtype.val id := fun S y' => hψ S y'
  have h1 := hl₀ t _ hψ'
  have h2 := mul_le_mul_of_nonneg_right hl2Impl (sum_nonneg fun b (_ : b ∈ univ) => value_nonneg_shift F hD hc hR hγ hψ' t b)
  linarith

theorem equiv_identity_shift_add_bot_mem (T : FamImpl B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.finrankEqSubmodule q).finrankEqSubmodule n z w x = T.finrankEqSubmodule (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [FamImpl.finrankEqSubmodule]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
  rfl

theorem value_ne_zero_elim_pos {T : FamImpl B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.finrankEqSubmodule n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => value_ne_zero_node_gt_add hw n (congrFun (congrFun h fun b _ => z b) fun b _ => w b)

end ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory
