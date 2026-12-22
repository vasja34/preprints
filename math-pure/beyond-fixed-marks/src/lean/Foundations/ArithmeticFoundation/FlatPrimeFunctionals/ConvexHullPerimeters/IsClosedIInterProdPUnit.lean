-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.LimDefault
public import TensorFoundation.TensorValuationMetrics.Cone

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

structure FamIsClosedIInterData (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [zModIsClosedIInterProdPUnit : Fintype Z]
  [hSubRel : Fintype W]
  [gramInProof : Fintype V]
  [gramIsClosedIInterProdPUnit : DecidableEq V]
  [hFinitePlaceIdentity : ∀ v, Fintype (X v)]
  T : FamImpl B Z W V X
  y : V → P

attribute [instance] FamIsClosedIInterData.zModIsClosedIInterProdPUnit FamIsClosedIInterData.hSubRel FamIsClosedIInterData.gramInProof FamIsClosedIInterData.gramIsClosedIInterProdPUnit FamIsClosedIInterData.hFinitePlaceIdentity


variable {B P : Type} [Fintype B] [DecidableEq B]

theorem add_identity_is_closed_i_inter_prod_p_unit {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (U : FamImpl B Z' W' V' X')
    (S T : FamImpl B Z W V X) : famTrans U (S + T) = famTrans U S + famTrans U T := by
  funext z w x; simp only [famTrans, single_identity_comap_submodule, Pi.add_apply, mul_add]

theorem refl_det_log [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) : ZXCondition (submoduleMemSubring B c) y (submoduleMemSubring B c') y :=
  ZXCondition.z_x_condition_y_trans (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (ProdCoeSortCondition.det_log (p := Classical.arbitrary P) fun _ _ _ _ _ _ => rfl) fun _ _ _ => by
      simp [submoduleMemSubring, FamImpl.famLabelledTensors, detIdentityProdCoeSortLoc, h]

namespace FamIsClosedIInterData

instance : Mul (FamIsClosedIInterData P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, SetoidMembership S.X T.X, famTrans S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (FamIsClosedIInterData P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, submoduleMemSubring B 1, Empty.elim⟩⟩

abbrev existsEncArr (S : FamIsClosedIInterData P B) (T : FamImpl B S.Z S.W S.V S.X) : FamIsClosedIInterData P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : FamIsClosedIInterData P B) : Prop := ZXCondition S.T S.y T.T T.y

def size (S : FamIsClosedIInterData P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : FamIsClosedIInterData P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := ZXCondition.trans h h'
theorem Le.pivot_in_proof (h : S.Le T) (U : FamIsClosedIInterData P B) : (U * S).Le (U * T) := ZXCondition.z_x_condition_fam_trans h
theorem z_x_condition_convex_hull_perimeters (S T : FamIsClosedIInterData P B) : (S * T).Le (T * S) := ZXCondition.z_x_condition_fam_zx_condition
theorem Le.z_x_condition (h : S.Le T) (U : FamIsClosedIInterData P B) : (S * U).Le (T * U) := ZXCondition.z_x_condition_fam h

theorem equiv_prod_assoc (S T U : FamIsClosedIInterData P B) : (S * T * U).Le (S * (T * U)) :=
  ZXCondition.z_x_condition_y (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => linearIndependentIdentity (fun v => a (.inl (.inl v))) (linearIndependentIdentity (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem z_x_condition_is_closed_i_inter_prod_p_unit (S T U : FamIsClosedIInterData P B) : (S * (T * U)).Le (S * T * U) :=
  (z_x_condition_convex_hull_perimeters ..).trans <| ((z_x_condition_convex_hull_perimeters T U).z_x_condition S).trans <| (equiv_prod_assoc U T S).trans <|
    (z_x_condition_convex_hull_perimeters ..).trans ((z_x_condition_convex_hull_perimeters T S).z_x_condition U)

theorem act_in_proof_is_closed_i_inter_prod_p_unit (S T U : FamIsClosedIInterData P B) : (S * (T * U)).Le (T * (S * U)) :=
  (z_x_condition_is_closed_i_inter_prod_p_unit ..).trans (((z_x_condition_convex_hull_perimeters S T).z_x_condition U).trans (equiv_prod_assoc ..))

theorem equiv_prod_p_unit (S : FamIsClosedIInterData P B) : (S * 1).Le S :=
  ZXCondition.z_x_condition_y (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v)) (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem equiv_prod_p_unit_is_closed_i_inter_prod_p_unit (S : FamIsClosedIInterData P B) : S.Le (S * 1) :=
  ZXCondition.z_x_condition_y (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := fun a => linearIndependentIdentity a fun _ => ())
    (fun v a a' H => by rcases v with v | v; exacts [H v rfl, rfl]) fun _ _ _ => (mul_one _).symm

theorem z_x_condition_linarith (S : FamIsClosedIInterData P B) : (1 * S).Le S := (z_x_condition_convex_hull_perimeters ..).trans (equiv_prod_p_unit S)
theorem z_x_condition_fam_is_closed_i_inter_data (S : FamIsClosedIInterData P B) : S.Le (1 * S) := (equiv_prod_p_unit_is_closed_i_inter_prod_p_unit S).trans (z_x_condition_convex_hull_perimeters ..)

theorem eval_identity_is_closed_i_inter_prod_p_unit [Nonempty P] (S : FamIsClosedIInterData P B) (i c) : (S.existsEncArr (evalIdentityPostNode i c)).Le 1 :=
  (z_x_condition_eval_identity i c S.y Empty.elim).trans (refl_det_log c one_ne_zero _)

theorem log_bound_is_closed_i_inter_prod_p_unit [Nonempty P] (h : S.T ≠ 0) : Le 1 S :=
  let ⟨z, w, x, h⟩ := iff_ne_iff_zero_apply.1 h
  (refl_det_log 1 h _).trans (z_x_condition_lim_default S.T S.y Empty.elim z w x)

end FamIsClosedIInterData

structure MonoFamIsClosedIInterData (f : FamIsClosedIInterData P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : FamIsClosedIInterData P B) (T T' : FamImpl B S.Z S.W S.V S.X), f (S.existsEncArr (T + T')) ≤ f (S.existsEncArr T) + f (S.existsEncArr T')

theorem MonoFamIsClosedIInterData.congr {f : FamIsClosedIInterData P B → ℝ} (h : MonoFamIsClosedIInterData f) {S T : FamIsClosedIInterData P B} (h1 : S.Le T) (h2 : T.Le S) : f S = f T :=
  le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem MonoFamIsClosedIInterData.size_bound_is_closed_i_inter_prod_p_unit [Nonempty P] {f : FamIsClosedIInterData P B → ℝ} (h : MonoFamIsClosedIInterData f) (S : FamIsClosedIInterData P B) : f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ t : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.existsEncArr (∑ i ∈ t, evalIdentityPostNode i (S.T i.1 i.2.1 i.2.2))) ≤ (t.card + 1) * f 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using h.mono (S.existsEncArr 0) 1 ZXCondition.aeval_iff
    | insert i t hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have := h.mono _ _ (S.eval_identity_is_closed_i_inter_prod_p_unit i (S.T i.1 i.2.1 i.2.2))
      refine (h.add ..).trans ?_
      push_cast; linarith
  have := key univ
  rwa [← t_eq_eval_identity] at this

theorem cone_gt_size [Nonempty P] : MulUnusedSectionVarsTheory.Cone (fun S : FamIsClosedIInterData P B => (S.size + 1 : ℝ)) {f | MonoFamIsClosedIInterData f} where
  closed := by
    have : {f : FamIsClosedIInterData P B → ℝ | MonoFamIsClosedIInterData f} = (⋂ S, {f | 0 ≤ f S}) ∩ ((⋂ S, ⋂ T, ⋂ _ : FamIsClosedIInterData.Le S T, {f | f S ≤ f T}) ∩
        ⋂ S : FamIsClosedIInterData P B, ⋂ T, ⋂ T', {f | f (S.existsEncArr (T + T')) ≤ f (S.existsEncArr T) + f (S.existsEncArr T')}) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [this]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter <|
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S => add_nonneg (hf.1 S) (hg.1 S), fun S T h => add_le_add (hf.2 S T h) (hg.2 S T h),
    fun S T T' => by have := hf.3 S T T'; have := hg.3 S T T'; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨fun S => mul_nonneg ha (hf.1 S), fun S T h => mul_le_mul_of_nonneg_left (hf.2 S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.3 S T T') ha).trans_eq (mul_add ..)⟩
  tr f hf U := ⟨fun S => hf.1 _, fun S T h => hf.2 _ _ (h.pivot_in_proof U), fun S T T' => by
    have := hf.3 (U * S) (famTrans U.T T) (famTrans U.T T')
    rwa [← add_identity_is_closed_i_inter_prod_p_unit] at this⟩
  comm f hf S T U := MonoFamIsClosedIInterData.congr hf (FamIsClosedIInterData.act_in_proof_is_closed_i_inter_prod_p_unit ..) (FamIsClosedIInterData.act_in_proof_is_closed_i_inter_prod_p_unit ..)
  one f hf S := MonoFamIsClosedIInterData.congr hf S.equiv_prod_p_unit S.equiv_prod_p_unit_is_closed_i_inter_prod_p_unit
  valuationLePow f hf U := ⟨hf.1 U, MonoFamIsClosedIInterData.size_bound_is_closed_i_inter_prod_p_unit hf U⟩

theorem log_identity_is_closed_i_inter_prod_p_unit [Nonempty P] {G : ℝ} (hG : 0 < G) {g : FamIsClosedIInterData P B → ℝ} (h : MonoFamIsClosedIInterData g) (h1 : g 1 = 1)
    (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : FamNodeData P B G, ∀ S : FamIsClosedIInterData P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have pos : ∀ S : FamIsClosedIInterData P B, S.T ≠ 0 → 0 < g S := fun S hS =>
    zero_lt_one.trans_le (h1 ▸ h.mono _ _ (FamIsClosedIInterData.log_bound_is_closed_i_inter_prod_p_unit hS))
  have evalDistinct : ∀ S T : FamIsClosedIInterData P B, S.Le T → S.T ≠ 0 →
      (if S.T = 0 then 0 else G * Real.log (g S)) ≤ if T.T = 0 then 0 else G * Real.log (g T) := fun S T H hS => by
    rw [ite_eq_right hS, ite_eq_right (ZXCondition.lam_ne_zero H hS)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (pos S hS) (h.mono _ _ H)) hG.le
  refine ⟨⟨fun T y => if T = 0 then 0 else G * Real.log (g ⟨_, _, _, _, T, y⟩), fun y => ite_eq_left rfl,
    fun y H hS => evalDistinct ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (ZXCondition.z_x_condition_trans H) hS,
    fun y H hS => evalDistinct ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (ZXCondition.z_x_condition_labelled_tensors H) hS, ?_, ?_, ?_, ?_⟩,
    fun S hS => ite_eq_right hS⟩
  · intro Z W Z' W' V X X' _ _ _ _ _ _ _ _ S T y hS hT
    rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (value_ne_zero_of_isomorphic hS hT), ← mul_add,
      ← Real.log_mul (pos _ hS).ne' (pos _ hT).ne', ← hm]
    exact congrArg (fun a => G * Real.log a) (h.congr (z_x_condition_fam_convex_hull_perimeters S T y) (z_x_condition_fam_lim_default S T y))
  · intro Z W V V' X _ _ _ _ _ _ _ f T y hT
    exact le_antisymm (evalDistinct ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, _⟩ (z_x_condition_push f T y) ((push_in_proof_loc f T y).lam_ne_zero hT))
      (evalDistinct ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, y⟩ (push_in_proof_loc f T y) hT)
  · intro V X _ _ _ T y hy
    split_ifs with hT
    · rfl
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
      rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
      exacts [⟨Classical.arbitrary P, fun v => isEmptyElim v⟩, ⟨y v, fun u => hy u v⟩]
    have : FamIsClosedIInterData.Le ⟨_, _, _, _, FamImpl.famLabelledTensors B T, y⟩ 1 :=
      ZXCondition.z_x_condition_y_trans (T := submoduleMemSubring B 1) (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun a _ => T a)
        (ProdCoeSortCondition.det_log (p := p) fun a a' _ _ H _ => congrArg T (funext fun v => H v (hp v))) fun _ _ _ => by
          simp [submoduleMemSubring, FamImpl.famLabelledTensors, detIdentityProdCoeSortLoc]
    rw [h.congr this (FamIsClosedIInterData.log_bound_is_closed_i_inter_prod_p_unit hT), h1, Real.log_one, mul_zero]
  · intro Z W V X _ _ _ _ _ S T y hS hT hST
    have e : ∀ U : FamImpl B Z W V X, U ≠ 0 → Real.exp ((if U = 0 then 0 else G * Real.log (g ⟨_, _, _, _, U, y⟩)) / G) =
        g ⟨_, _, _, _, U, y⟩ := fun U hU => by
      rw [ite_eq_right hU, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (pos _ hU)]
    rw [e _ hS, e _ hT, e _ hST]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
