-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.InlInr
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.InsertUnionCondition

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : NodePosSigmaData B} (t : SignTypeValCondition D Z W) (T : FamImpl B Z W V X) (T₀ : FamImpl B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev Lst : Type := W₀ × (Z₀ → t.FrameCondition) × Option Z₀

def isLeftIsLeftNode (D : NodePosSigmaData B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def sumLePowIsLeftNode (b : B) : Finset (Lst Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def polynomialMvPolynomialIsLeftNode : (∀ p, SetoidMembership (fun v => X v × X₀ v) (fun _ : D.A => Lst Z₀ W₀ t) p) → ℚ :=
  ((T.kroneckerMapEqTrace T₀).famSetoidMembership D.node (sumLePowIsLeftNode Z₀ W₀ t)).fderivEqMul (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * adjoinEqTop (z.1.2 ∈ s b) * adjoinEqTop (z.2.2.2 = isLeftIsLeftNode D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev IsLeftCarrier : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.FrameCondition)

def sizeZMod (h : IsLeftCarrier Z₀ W₀ X X₀ t) (b : B) : Lst Z₀ W₀ t := (h.1.2.2 b, h.2 b, isLeftIsLeftNode D b (h.1.2.1 b))

def isLeftConvexHullPerimeters (h : IsLeftCarrier Z₀ W₀ X X₀ t) : ℚ :=
  adjoinEqTop (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    postInProof t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def lstIsLeftNode : ∀ p, IsLeftCarrier Z₀ W₀ X X₀ t → SetoidMembership (fun v => X v × X₀ v) (fun _ : Q D => Lst Z₀ W₀ t) p → ℚ
  | .inl v, h, x => adjoinEqTop (x = h.1.1 v)
  | .inr q, h, x => adjoinEqTop (q.isLeft → x = sizeZMod t h (mulEqZero D q))

def inlIsLeftNode {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    SetoidMembership Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → SetoidMembership Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem node_eq_inr {A M : Type} (node : A → B) (ArithmeticActionDenCondition : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, SetoidMembership X (fun _ : A => M) p) : T.famSetoidMembership node ArithmeticActionDenCondition z w x =
      adjoinEqTop ((∀ b, (z b).2 ∈ ArithmeticActionDenCondition b) ∧ ∀ a, x (.inr a) = (z (node a)).2) * T (fun b => (z b).1) w fun v => x (.inl v) := by
  rw [FamImpl.famSetoidMembership, adjoinEqTop, ite_mul, one_mul, zero_mul]
  congr

theorem lst_eq_inl (x : ∀ p, SetoidMembership (fun v => X v × X₀ v) (fun _ : Q D => Lst Z₀ W₀ t) p) :
    mvPowerSeriesDvdDiagonal (isLeftConvexHullPerimeters t T T₀ s) (lstIsLeftNode t) x = polynomialMvPolynomialIsLeftNode t T T₀ s fun p => inlIsLeftNode p (x (Sum.map id Sum.inl p)) := by
  let e : ((B → Z₀) × (B → W₀)) × (B → Z₀ → t.FrameCondition) × (B → Z) → B → (Z × Z₀) × Lst Z₀ W₀ t :=
    fun k b => ((k.2.2 b, k.1.1 b), k.1.2 b, k.2.1 b, isLeftIsLeftNode D b (k.1.1 b))
  have he : Function.Injective e := fun k k' h => by
    simp only [e, funext_iff, Prod.ext_iff] at h ⊢
    exact ⟨⟨fun b => (h b).1.2, fun b => (h b).2.1⟩, fun b => (h b).2.2.1, fun b => (h b).1.1⟩
  rw [polynomialMvPolynomialIsLeftNode, FamImpl.fderivEqMul, ← Fintype.sum_of_injective e he _ _ (fun z hz => ?_) fun _ => rfl]
  · rw [mvPowerSeriesDvdDiagonal, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := _ × _),
      Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_]
    · refine sum_congr rfl fun inrEqPow _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      have hmem : ∀ b, (inrEqPow.2 b, l b, isLeftIsLeftNode D b (inrEqPow.1 b)) ∈ sumLePowIsLeftNode Z₀ W₀ t b := fun b => by
        by_cases hb : D.pt b = true <;> simp [sumLePowIsLeftNode, isLeftIsLeftNode, hb]
      simp only [isLeftConvexHullPerimeters, postInProof, FamImpl.fderivEqMul, Fintype.prod_sum_type, lstIsLeftNode, prod_identity, e, node_eq_inr, FamImpl.kroneckerMapEqTrace, tensorKroneckerProduct,
        inlIsLeftNode, mul_sum, sum_mul, prod_mul_distrib, Sum.map_inl, Sum.map_inr, id]
      refine sum_congr rfl fun z _ => ?_
      have key : (∀ q : Q D, q.isLeft → x (.inr q) = sizeZMod t ((fun v => x (.inl v), inrEqPow), l) (mulEqZero D q)) ↔ _ :=
        ⟨fun k => And.intro hmem fun a => k (.inl a) rfl,
          fun k => Sum.forall.2 ⟨fun a _ => k.2 a, fun _ h => nomatch h⟩⟩
      rw [propext_exacts_eq key]
      simp only [sizeZMod, mulEqZero, Sum.elim_inl, implies_true, one_identity_convex_hull_perimeters]
      ring
    · obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 hξ
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (value_eq_zero_convex_hull_perimeters hvImpl.symm))
  · have : ∃ b, (z b).2.2.2 ≠ isLeftIsLeftNode D b (z b).1.2 := by
      by_contra! k
      exact hz ⟨((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1, fun b => (z b).1.1),
        funext fun b => by simp only [e, ← k b]⟩
    obtain ⟨b, hb⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (by rw [value_eq_zero_convex_hull_perimeters hb, mul_zero])) _

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_bound_is_left_node {b : B} (hb : ¬D.pt b = true) : Real.log (sumLePowIsLeftNode Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.FrameCondition) := by
  have hl : 0 ≤ Fintype.card Z₀ * Real.log (Fintype.card t.FrameCondition) := by
    have := Real.log_natCast_nonneg (Fintype.card t.FrameCondition)
    positivity
  simp only [sumLePowIsLeftNode, hb, card_product, card_univ, Fintype.card_fun, Bool.false_eq_true, ite_false, card_singleton,
    mul_one, Nat.cast_mul, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card W₀) with h | h
  · simpa [h] using hl
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

def inlInrIsLeftNode {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, SetoidMembership Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def lstInlInr (p : V ⊕ Q D) (h : IsLeftCarrier Z₀ W₀ X X₀ t)
    (x : SetoidMembership (fun v => X v × X₀ v) (fun _ : Q D => Lst Z₀ W₀ t) p) : ℚ :=
  lstIsLeftNode t p h x * adjoinEqTop (∀ b, p ∈ inrIsBoundedRangeCons V (fun q => mulEqZero D q = b) → inlInrIsLeftNode p x = some (sizeZMod t h b))

def mvPolynomialLeCard (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] : (V ⊕ Q D → D.J → Z₀ → t.TrdegOverCondition) → ℚ :=
  inlGt (fun _ : D.J => Z₀ → t.TrdegOverCondition) fun j => inrIsBoundedRangeCons V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def valuationConditionGt : PostCarrierPostNode Z₀ W₀ X X₀ t ≃ IsLeftCarrier Z₀ W₀ X X₀ t × (D.J → Z₀ → t.TrdegOverCondition) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem inl_gt_mul_one : IsRationalTensorRestriction (submodulePostNode t T T₀ s ∅) (tensorKroneckerProduct (mvPowerSeriesDvdDiagonal (isLeftConvexHullPerimeters t T T₀ s) (lstInlInr t)) (mvPolynomialLeCard t Z₀ V)) := by
  rw [submodulePostNode, mvPolynomialLeCard, inlGt, mul_identity_equivalence_loc]
  refine mul_sum_sum_comm (valuationConditionGt t) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.loc_in_proof_equivalence_loc (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [submoduleConvexHullPerimeters, lstInlInr, lstIsLeftNode, DistConditionLabelSpaceGeometry, valuationConditionGt]
  refine Loc.loc_in_proof_convex_hull_perimeters (equivalence_gt eq_equivalence (equivalence_dist_condition
      (fun j => inrIsBoundedRangeCons V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (sizeZMod t (valuationConditionGt t h).1 (mulEqZero D q), (valuationConditionGt t h).2))
    (fun (y : Lst Z₀ W₀ t × (D.J → Z₀ → t.TrdegOverCondition)) (x : SubmoduleInProof Z₀ W₀ t) => adjoinEqTop (q.isLeft → x.1.2 = y.1.1) *
      adjoinEqTop (ValuationConditionConjCondition ∅ q → some x.1.1 = y.1.2.2) *
        adjoinEqTop (x.2.1 = fun ι => loc_post_node t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_ (fun h _ y => ?_)
    fun h _ x => ?_
  · rintro ⟨μ, m⟩ ⟨μ', m'⟩ ⟨rfl, hm⟩
    rcases q with a | j | j
    · rfl
    · simp only [loc_post_node, show m j = m' j from hm j (by simp)]
    · simp only [loc_post_node, show m j = m' j from hm j (by simp)]
  · rw [submodule_eq_mul, lstInlInr, lstIsLeftNode, ← submodule_eq_mul]
    congr 1
    refine propext_exacts_eq ⟨fun k => Option.some.inj (k.2 _ (inr_iff.2 rfl)), fun k => ⟨fun _ => k, fun b hb => ?_⟩⟩
    exact inr_iff.1 hb ▸ congrArg some k
  · simp only [submoduleConvexHullPerimeters, gen, exacts_eq t (not_elim_condition q)]
    congr 2
    · refine propext_exacts_eq (forall_congr' fun hq => ?_)
      have hptImpl : D.pt (mulEqZero D q) = true := (hq.resolve_left (not_elim_condition q)).2
      simp [sizeZMod, isLeftIsLeftNode, valuationConditionGt, hptImpl]
    · rcases q with a | j | j <;> rfl

variable {ε γ₀ Φ : ℝ} (hD : D.ValuationCondition ε γ₀) (F : Flat) (y : V → EuclideanPlane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem is_left_identity (b : B) : (inrIsBoundedRangeCons V fun q : Q D => q.isLeft ∧ mulEqZero D q = b).Nonempty :=
  let ⟨a, ha⟩ := hD.g_eq_inl b
  ⟨.inr (.inl a), inr_iff.2 ⟨rfl, ha⟩⟩

theorem empty_le_log [Fintype W] (hΦ : NodePolynomialCondition F.toTensorValuation (T.kroneckerMapEqTrace T₀) y D.node D.pos Φ fun b => sinInProof (D.valuationIdentityLength b))
    (h0 : submodulePostNode t T T₀ s ∅ ≠ 0) : F.val (labelledTensor (submodulePostNode t T T₀ s ∅) (D.elimPosSignElimination y)) ≤
      Φ + (∑ b, sinInProof (D.valuationIdentityLength b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.sumSmallGt b := by
  have hsub : ∀ b, (inrIsBoundedRangeCons V fun q : Q D => q.isLeft ∧ mulEqZero D q = b) ⊆ inrIsBoundedRangeCons V fun q => mulEqZero D q = b :=
    fun b => inr_inclusion fun _ h => h.2
  have flagInProof : ∀ b, ∀ u ∈ inrIsBoundedRangeCons V fun q : Q D => q.isLeft ∧ mulEqZero D q = b, ∀ (h : IsLeftCarrier Z₀ W₀ X X₀ t) x,
      lstIsLeftNode t u h x ≠ 0 → inlInrIsLeftNode u x = some (sizeZMod t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_inr v)
    · obtain ⟨hq, rfl⟩ := inr_iff.1 hu
      exact congrArg some (equivalence_in_proof hx hq)
  have hres := inl_gt_mul_one t T T₀ s
  have h1 : mvPowerSeriesDvdDiagonal (isLeftConvexHullPerimeters t T T₀ s) (lstInlInr t) ≠ 0 := fun h =>
    hres.lam_ne_zero h0 (by rw [h]; exact funext fun _ => zero_mul _)
  have h2 : polynomialMvPolynomialIsLeftNode t T T₀ s ≠ 0 := fun h => value_ne_zero_insert_union_condition (is_left_identity hD) hsub flagInProof h1
    (funext fun x => by rw [lst_eq_inl, h]; rfl)
  have v1 : F.val (labelledTensor (polynomialMvPolynomialIsLeftNode t T T₀ s) (Sum.elim y D.pos)) ≤ _ := hΦ _ _ _ _ h2
  have v2 := F.value_nonneg_ne_iff_le (Sum.map id Sum.inl) (mvPowerSeriesDvdDiagonal (isLeftConvexHullPerimeters t T T₀ s) (lstIsLeftNode t)) (polynomialMvPolynomialIsLeftNode t T T₀ s) (fun _ _ => 1)
    inlIsLeftNode (fun x => by rw [lst_eq_inl, prod_const_one, one_mul]) (D.elimPosSignElimination y)
  rw [show D.elimPosSignElimination y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl] at v2
  have v3 : ∑ b, sinInProof (D.valuationIdentityLength b) * Real.log (sumLePowIsLeftNode Z₀ W₀ t b).card ≤ ∑ b, sinInProof (D.valuationIdentityLength b) *
      (Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.FrameCondition)) := sum_le_sum fun b _ => by
    by_cases hb : D.pt b = true
    · rw [hD.onePointIdentityIsLeftNode b hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (log_bound_is_left_node t hb) (value_nonneg_exists_flat (bornology_is_bounded_is_bounded_range_cons b))
  have gLePow := polynomial_identity_insert_union_condition F (D.elimPosSignElimination y) (isLeftConvexHullPerimeters t T T₀ s) (fun _ => inlInrIsLeftNode) (fun b h => some (sizeZMod t h b))
    (is_left_identity hD) hsub flagInProof
  simp only [inr_eq_x_identity, x_identity_identity] at gLePow
  have isDedekindDomainHeightOneSpectrum := mul_nonpos_of_nonpos_of_nonneg
    (sum_nonpos (s := univ) fun b _ => sub_nonpos.2 (x_identity_bound (r := fun q => mulEqZero D q = b) hD fun _ h => h))
    (Real.log_natCast_nonneg (Fintype.card (Option (Lst Z₀ W₀ t))))
  have v6 : F.val (labelledTensor (mvPolynomialLeCard t Z₀ V) (D.elimPosSignElimination y)) =
      Fintype.card Z₀ * ∑ j, D.lengthInProof j * Real.log (Fintype.card t.TrdegOverCondition) := by
    simp only [mvPolynomialLeCard, polynomial_eq_log, inr_eq_x_identity, x_identity_identity_is_bounded_range_cons, Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_sum,
      mul_left_comm]
  have hCardEqCardFin : F.val (labelledTensor (submodulePostNode t T T₀ s ∅) (D.elimPosSignElimination y)) ≤ _ := (F.finrank_bound hres _).trans (F.mul_le_max ..)
  change F.val (labelledTensor (mvPowerSeriesDvdDiagonal (isLeftConvexHullPerimeters t T T₀ s) (lstInlInr t)) _) ≤ _ at gLePow
  simp only [← sum_mul] at v3
  simp only [sum_eq_log_inl_inr, ← sum_mul] at v6 ⊢
  linarith

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
