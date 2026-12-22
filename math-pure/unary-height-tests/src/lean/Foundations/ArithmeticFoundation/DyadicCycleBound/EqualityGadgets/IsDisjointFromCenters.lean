-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ComapEqValuation
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ExtendSupp

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixAddSubgroup
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

variable [Val] {D i x w s : ℕ} {p : AddMonoidAlgebraData} {ι : Type}

def addSubgroupEqualityGadgets (y : Bool → AddSubgroupInProof x w → F) (t : Bool × AddSubgroupInProof x w → F) : Fin 4 → AddSubgroupInProof x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def submoduleIsDisjointFromCenters (S : SubalgebraExtendSupp D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F) (y : AddSubgroupInProof x w → F)
    (f₁ : AddSubgroupInProof c w → F) (t₁ : AddSubgroupInProof (x + 1 - c) w → F) (t : Bool × AddSubgroupInProof x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def submoduleCond (S : SubalgebraExtendSupp D i p x w s) (h b : Bool) (z y : AddSubgroupInProof x w → F) (t : Bool × AddSubgroupInProof x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  cond b (adjoinEqTop (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : SubalgebraExtendSupp D i p x w s)

lemma subgroup_gt_submodule_is_disjoint_from_centers [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → AddSubgroupInProof x w → F} {f₁ : (ι → F) → AddSubgroupInProof c w → F} {t₁ : (ι → F) → AddSubgroupInProof (x + 1 - c) w → F}
    {t : (ι → F) → Bool × AddSubgroupInProof x w → F} (hθ : ∀ k, CompCondition (θ · k)) (hy : ∀ k, CompCondition (y · k)) (hf : ∀ k, CompCondition (f₁ · k))
    (ht₁ : ∀ k, CompCondition (t₁ · k)) (ht : ∀ k, CompCondition (t · k)) :
    SubgroupValLeftNeZeroOfMul D i ((x + 4) * s) fun u => submoduleIsDisjointFromCenters S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  swap
  · exact (S.addSubgroupIsDisjointFromCenters c 2 (fun _ => hθ _) hy hf ht₁).mono (by nlinarith) fun _ => rfl
  let κ := (ι ⊕ AddSubgroupInProof c w) ⊕ AddSubgroupInProof (x + 1 - c) w
  let r : ι → κ := fun j => .inl (.inl j)
  have v0 : ∀ q : AddSubgroupInProof c w, CompCondition fun u : κ → F => u (.inl (.inr q)) := fun _ => .exists_arithmetic_abelian_heights _
  have v1 : ∀ q : AddSubgroupInProof (x + 1 - c) w, CompCondition fun u : κ → F => u (.inr q) := fun _ => .exists_arithmetic_abelian_heights _
  refine (((S.addSubgroupIsDisjointFromCenters c 0 (fun k => (hθ ((), k)).support_eq_algebra_map r) (fun k => (hy k).support_eq_algebra_map r) v0 v1).mul
    (S.addSubgroupIsDisjointFromCenters c 1 (fun k => (hθ ((), k)).support_eq_algebra_map r) (fun k => (ht (false, k)).support_eq_algebra_map r) v0 fun k => (ht₁ k).support_eq_algebra_map r)).mul
    (S.addSubgroupIsDisjointFromCenters c 3 (fun k => (hθ ((), k)).support_eq_algebra_map r) (fun k => (ht (true, k)).support_eq_algebra_map r) (fun k => (hf k).support_eq_algebra_map r)
      v1)).mpr_in_proof.mpr_in_proof.mono ?_ fun _ => rfl
  have : (c + (x + 1 - c)) * w ≤ (x + 1) * s := Nat.mul_le_mul (by omega) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma subgroup_gt_submodule (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → AddSubgroupInProof x w → F} {t : (ι → F) → Bool × AddSubgroupInProof x w → F}
    (hz : ∀ k, CompCondition (z · k)) (hy : ∀ k, CompCondition (y · k)) (ht : ∀ k, CompCondition (t · k)) :
    SubgroupValLeftNeZeroOfMul D i ((x + 4) * s) fun u => submoduleCond S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.subgroup_gt h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, ht _, hz _, ht _]
  · refine (SubgroupValLeftNeZeroOfMul.fderiv_bound (submodule_gt_lie_subalgebra_lie_span hz hy)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left x hs]

lemma submodule_eq_add_subgroup_is_disjoint_from_centers (c : Fin (x + 1)) (y : Bool → AddSubgroupInProof x w → F) (t : Bool × AddSubgroupInProof x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, submoduleIsDisjointFromCenters S c b θ (y b) f₁ t₁ t = hat S.P c (addSubgroupEqualityGadgets y t) := by
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (.refl F)) _ _ fun θ => ?_
  simp only [Fintype.prod_bool, submoduleIsDisjointFromCenters, cond, mul_sum]
  refine Eq.trans (sum_congr rfl fun f₁ _ => sum_comm.trans (sum_congr rfl fun f₀ _ => sum_comm)) (sum_comm.trans ?_)
  refine sum_congr rfl fun f₀ _ => sum_congr rfl fun f₁ _ => sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_comm ..))

lemma submodule_eq_add_subgroup_bool (h : Bool) (y : Bool → AddSubgroupInProof x w → F) (t : Bool × AddSubgroupInProof x w → F) :
    ∑ z, ∏ b, submoduleCond S h b z (y b) t = S.G h (addSubgroupEqualityGadgets y t) := by
  simp only [Fintype.prod_bool, submoduleCond, cond, sum_identity_bool]
  rfl

def idealInclusion (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def idealInclusionIsDisjointFrom (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := adjoinEqTop (idealInclusion c q.1 = q.2)
def IsDisjointFromCenters (m : Bool × Fin (x + 2) → F) (σ : SubmoduleElimComp x w → F) : Prop := ∀ q : SubmoduleElimComp x w, m (q.1, q.2.1) = 0 → σ q = 0
def depIsDisjointFromCenters (c : Fin (x + 1)) (q : AddSubgroupInProof c w) : SubmoduleElimComp x w := (true, ⟨idealInclusion c true, q⟩)
def submoduleAddSubgroupInProof (c : Fin (x + 1)) (q : AddSubgroupInProof (x + 1 - c) w) : SubmoduleElimComp x w := (false, ⟨idealInclusion c false, q⟩)

lemma elim_eq_card_is_disjoint_from_centers (c : Fin (x + 1)) (H : (AddSubgroupInProof c w → F) → (AddSubgroupInProof (x + 1 - c) w → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ σ : SubmoduleElimComp x w → F, adjoinEqTop (IsDisjointFromCenters (idealInclusionIsDisjointFrom c) σ) * H (fun q => σ (depIsDisjointFromCenters c q)) (fun q => σ (submoduleAddSubgroupInProof c q)) =
      ∑ f, ∑ t, H f t := by
  have inj : (Sum.elim (depIsDisjointFromCenters c) (submoduleAddSubgroupInProof c) : _ → SubmoduleElimComp x w).Injective := by
    rintro (q | q) (q' | q') h
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
  have := range_identity_tactic_sign_type 0 _ inj fun u => H (fun q => u (.inl q)) fun q => u (.inr q)
  rw [inl_eq_sum] at this
  refine Eq.trans (sum_congr rfl fun σ _ => congrArg (· * _) (propext_exacts_eq (forall_congr' ?_))) this
  rintro ⟨h, c', q⟩
  refine imp_congr_left (iff_r.trans (not_congr ⟨fun e => ?_, ?_⟩))
  · dsimp only at e
    subst e
    cases h
    exacts [⟨.inr q, rfl⟩, ⟨.inl q, rfl⟩]
  · rintro ⟨k | k, e⟩ <;> cases e <;> rfl
lemma is_disjoint_from_centers_eq_r (r : SubmoduleAddMonoidAlgebraFrame) : ∑ σ : SubmoduleElimComp x w → F, adjoinEqTop (IsDisjointFromCenters 0 σ) * r = r := by
  simp only [IsDisjointFromCenters, Pi.zero_apply, forall_const, ← funext_iff, sum_identity_bool]
lemma card_le_add_is_disjoint_from_centers : card (SubmoduleElimComp x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_right w c.2.le).trans_eq (by simp))

def elimLastIsDisjointFromCenters : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (elimComapEqValuation none fun _ : Unit => Fin.last x) (idealInclusionIsDisjointFrom c))
    fun h => Sum.elim (elimComapEqValuation (some h) Fin.castSucc) 0
lemma a_identity_is_disjoint_from_centers {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' :=
  ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
lemma elim_last : (elimLastIsDisjointFromCenters (x := x)).Injective := by
  rintro (c | h) (c' | h') k
  · have := p_iff_comap_eq_valuation.1 ((congrFun (a_identity_is_disjoint_from_centers k).2 (true, idealInclusion c true)).symm.trans (one_identity_equivalence_loc rfl))
    exact congrArg _ (Fin.ext (congrArg Fin.val this).symm)
  · cases t_identity_comap_eq_valuation (a_identity_is_disjoint_from_centers k).1
  · cases t_identity_comap_eq_valuation (a_identity_is_disjoint_from_centers k).1
  · cases t_identity_comap_eq_valuation (a_identity_is_disjoint_from_centers k).1; rfl

def submoduleIsLeftCondition (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : AddSubgroupInProof x w → F) (σ : SubmoduleElimComp x w → F) (t : Bool × AddSubgroupInProof x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (IsLeftCondition (fun j => u (.inl j)) θ) * adjoinEqTop (IsDisjointFromCenters (fun j => u (.inr j)) σ) * comapEqValuation elimLastIsDisjointFromCenters u
    (Sum.elim (fun c => submoduleIsDisjointFromCenters S c b (inrComapEqValuation (fun _ => Fin.last x) θ) y (fun q => σ (depIsDisjointFromCenters c q)) (fun q => σ (submoduleAddSubgroupInProof c q)) t)
      fun h => submoduleCond S h b (inrComapEqValuation Fin.castSucc θ) y t)

lemma inl_eq_elim_last {b u θ y σ t} (h : submoduleIsLeftCondition S b u θ y σ t ≠ 0) :
    IsLeftCondition (fun j => u (.inl j)) θ ∧ IsDisjointFromCenters (fun j => u (.inr j)) σ ∧ ∃ m, u = elimLastIsDisjointFromCenters m :=
  ⟨prod_identity_indep (left_ne_zero_of_mul (left_ne_zero_of_mul h)), prod_identity_indep (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    a_eq_mask_submodule (right_ne_zero_of_mul h)⟩

variable (y : Bool → AddSubgroupInProof x w → F) (σ : Bool → SubmoduleElimComp x w → F) (t : Bool × AddSubgroupInProof x w → F)
lemma submodule_eq_is_disjoint_from_centers_is_disjoint_from_centers (c) : ∑ θ, ∏ b, submoduleIsLeftCondition S b (elimLastIsDisjointFromCenters (.inl c)) θ (y b) (σ b) t =
    (∏ b, adjoinEqTop (IsDisjointFromCenters (idealInclusionIsDisjointFrom c) (σ b))) *
      ∑ θ, ∏ b, submoduleIsDisjointFromCenters S c b θ (y b) (fun q => σ b (depIsDisjointFromCenters c q)) (fun q => σ b (submoduleAddSubgroupInProof c q)) t := by
  rw [← elim_eq_sum (R := Fin (x + 1)) none (e := fun _ : Unit => Fin.last x) fun _ _ _ => rfl, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [submoduleIsLeftCondition, mask_submodule_identity elim_last, prod_mul_distrib, prod_identity (X := Bool) fun _ => IsLeftCondition _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
lemma submodule_eq_is_disjoint_from_centers (h) : ∑ θ, ∏ b, submoduleIsLeftCondition S b (elimLastIsDisjointFromCenters (.inr h)) θ (y b) (σ b) t =
    (∏ b, adjoinEqTop (IsDisjointFromCenters 0 (σ b))) * S.G h (addSubgroupEqualityGadgets y t) := by
  rw [← submodule_eq_add_subgroup_bool, ← elim_eq_sum (some h) (Fin.castSucc_injective x), mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [submoduleIsLeftCondition, mask_submodule_identity elim_last, prod_mul_distrib, prod_identity (X := Bool) fun _ => IsLeftCondition _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)

lemma submodule_eq_elim_is_disjoint_from_centers (m) : ∑ θ, ∑ σ, ∏ b, submoduleIsLeftCondition S b (elimLastIsDisjointFromCenters m) θ (y b) σ t =
    m.elim (hat S.P · (addSubgroupEqualityGadgets y t)) (S.G · (addSubgroupEqualityGadgets y t)) := by
  rw [sum_comm]
  rcases m with c | h
  · simp only [submodule_eq_is_disjoint_from_centers_is_disjoint_from_centers S y (fun _ => _), prod_identity, forall_const]
    rw [elim_eq_card_is_disjoint_from_centers c fun f₁ t₁ => ∑ θ, ∏ b, submoduleIsDisjointFromCenters S c b θ (y b) f₁ t₁ t, Sum.elim_inl, ← submodule_eq_add_subgroup_is_disjoint_from_centers]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  · simp only [submodule_eq_is_disjoint_from_centers S y (fun _ => _), prod_identity, forall_const, is_disjoint_from_centers_eq_r, Sum.elim_inr]

abbrev addSubgroupSubmoduleIsDisjointFromCenters (x w : ℕ) (h : Bool) : Bool × (AddSubgroupInProof x w ⊕ SubmoduleElimComp x w) ⊕ Bool × AddSubgroupInProof x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma cut_out_in_weight_gt_is_disjoint_from (h : Bool) (m : Bool × Fin (x + 2) → F) :
    CutOutInWeightImpl (addSubgroupSubmoduleIsDisjointFromCenters x w h) 0 fun Y => ∏ b, adjoinEqTop (IsDisjointFromCenters m fun q => Y (.inl (b, .inr q))) :=
  ((CutOutInWeightImpl.inl_mem_inr fun b => CutOutInWeightImpl.inl_mem_inr fun q : SubmoduleElimComp x w => cut_out_in_weight_gt_bool (fun _ : Unit => .inl (b, .inr q)) _ (fun _ => rfl)
    fun u => adjoinEqTop (m (q.1, q.2.1) = 0 → u () = 0)).mono (by simp)).congr fun Y => by simp only [prod_identity, IsDisjointFromCenters]

lemma cut_out_in_weight_gt_submodule_is_disjoint_from_centers (h : Bool) (c : Fin (x + 1)) : CutOutInWeightImpl (addSubgroupSubmoduleIsDisjointFromCenters x w h) ((x + 1 - idealInclusion c h) * w + w) fun Y =>
    ∑ θ, ∏ b, submoduleIsDisjointFromCenters S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (depIsDisjointFromCenters c q))))
      (fun q => Y (.inl (b, .inr (submoduleAddSubgroupInProof c q)))) fun q => Y (.inr q) := by
  refine (cut_out_in_weight_gt_sum (b := (x + 1 - idealInclusion c h) * w) fun θ => ?_).mono (by simp)
  let P := fun v => S.P c v fun k => θ ((), k)
  have k2Impl := cut_out_in_weight_gt_r (sd := addSubgroupSubmoduleIsDisjointFromCenters x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (depIsDisjointFromCenters c q)))
    (fun q => .inl (true, .inr (submoduleAddSubgroupInProof c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (P 2)
  cases h
  · have k1Impl := fun f₀ => cut_out_in_weight_gt_equality_gadgets (sd := addSubgroupSubmoduleIsDisjointFromCenters x w false) (fun q => .inr (false, q))
      (fun q => .inl (false, .inr (submoduleAddSubgroupInProof c q))) true (fun _ => rfl) (fun _ => rfl) fun X t₁ => P 1 X f₀ t₁
    have hKeyIdentityIsDisjointFromCenters := fun f₀ => cut_out_in_weight_gt_r (sd := addSubgroupSubmoduleIsDisjointFromCenters x w false) (fun q => .inl (false, .inl q))
      (fun q => .inr (true, q)) (fun q => .inl (false, .inr (depIsDisjointFromCenters c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₃ f₁ => ∑ t₀, P 0 X₀ f₀ t₀ * P 3 X₃ f₁ t₀
    refine ((k2Impl.mul (cut_out_in_weight_gt_sum fun f₀ => (k1Impl f₀).mul (hKeyIdentityIsDisjointFromCenters f₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [idealInclusion, Nat.cast_sub c.2.le]
    · refine (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_congr rfl fun f₀ _ => ?_))
      rw [mul_sum]
      exact sum_congr rfl fun t₀ _ => (mul_assoc ..).trans (mul_left_comm ..)
  · have k3 := fun t₀ => cut_out_in_weight_gt_equality_gadgets (sd := addSubgroupSubmoduleIsDisjointFromCenters x w true) (fun q => .inr (true, q))
      (fun q => .inl (false, .inr (depIsDisjointFromCenters c q))) true (fun _ => rfl) (fun _ => rfl) fun X f₁ => P 3 X f₁ t₀
    have hInlIdentityIsDisjointFromCenters := fun t₀ => cut_out_in_weight_gt_r (sd := addSubgroupSubmoduleIsDisjointFromCenters x w true) (fun q => .inl (false, .inl q))
      (fun q => .inr (false, q)) (fun q => .inl (false, .inr (submoduleAddSubgroupInProof c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₁ t₁ => ∑ f₀, P 0 X₀ f₀ t₀ * P 1 X₁ f₀ t₁
    refine ((k2Impl.mul (cut_out_in_weight_gt_sum fun t₀ => (hInlIdentityIsDisjointFromCenters t₀).mul (k3 t₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [idealInclusion, Nat.cast_sub c.2.le]
    · exact (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun t₀ _ => (sum_mul ..).symm)))

lemma cut_out_in_weight_gt_add_subgroup (h : Bool) (G : (Fin 4 → AddSubgroupInProof x w → F) → SubmoduleAddMonoidAlgebraFrame) : CutOutInWeightImpl (addSubgroupSubmoduleIsDisjointFromCenters x w h) (x * w) fun Y =>
    G (addSubgroupEqualityGadgets (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  have k := fun (T : (AddSubgroupInProof x w → F) → (Bool × AddSubgroupInProof x w → F) → (AddSubgroupInProof x w → F) → SubmoduleAddMonoidAlgebraFrame) =>
    (cut_out_in_weight_gt_comap_eq_valuation (sd := addSubgroupSubmoduleIsDisjointFromCenters x w h) (fun q => .inr (h, q)) true (fun _ => by simp) fun u =>
      cut_out_in_weight_gt_equality_gadgets (fun q : Bool × AddSubgroupInProof x w => .inl (q.1, .inl q.2)) (fun q => .inr (!h, q)) false (fun _ => rfl)
        (fun _ => by simp) (T u)).mono (b' := x * w) (by simp)
  cases h
  · exact k fun u y v => G ![fun q => y (false, q), u, fun q => y (true, q), v]
  · exact k fun u y v => G ![fun q => y (false, q), v, fun q => y (true, q), u]

lemma subgroup_gt_submodule_nonempty [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → AddSubgroupInProof x w → F} {σ : (ι → F) → SubmoduleElimComp x w → F}
    {t : (ι → F) → Bool × AddSubgroupInProof x w → F} (hu : ∀ k, CompCondition (u · k)) (hθ : ∀ k, CompCondition (θ · k)) (hy : ∀ k, CompCondition (y · k))
    (hσ : ∀ k, CompCondition (σ · k)) (ht : ∀ k, CompCondition (t · k)) :
    SubgroupValLeftNeZeroOfMul D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => submoduleIsLeftCondition S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((subgroup_gt_comap_eq_valuation (fun j => hu (.inl j)) hθ).mul (SubgroupValLeftNeZeroOfMul.fderiv_bound (submodule_gt fun q : SubmoduleElimComp x w =>
    submodule_gt_arg_comp (hu (.inr (q.1, q.2.1))) (hσ q) (hσ q) fun a b _ => a = 0 → b = 0))).mul
    (subgroup_gt_mask_submodule (s := (x + 4) * s) hu ?_)).mono ?_ fun _ => rfl
  · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [subgroup_gt_submodule_is_disjoint_from_centers S hs c b (fun _ => hθ _) hy (fun _ => hσ _) (fun _ => hσ _) ht,
      subgroup_gt_submodule S hs h b (fun _ => hθ _) hy ht]
  · have h1 := (card_le_add_is_disjoint_from_centers (x := x) (w := w)).trans (by gcongr : _ ≤ 2 * ((x + 2) * ((x + 2) * s)))
    have h2 := Nat.mul_le_mul_left (2 + (x + 1)) hs
    generalize card (SubmoduleElimComp x w) = n at h1 ⊢
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]

lemma one_bound_is_disjoint_from_centers (c : Fin (x + 1)) (h : Bool) : wt (fun c' => idealInclusionIsDisjointFrom c (h, c')) ≤ 1 := by
  simp [wt, idealInclusionIsDisjointFrom, p_iff_comap_eq_valuation, filter_eq]

private lemma submodule_identity_is_disjoint_from_centers_equality_gadgets {c θ y f₁ t₁ t} :
    submoduleIsDisjointFromCenters S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma submodule_identity_is_disjoint_from_centers {h z y t} : submoduleCond S h true z y t = adjoinEqTop (z = y) := (rfl)
private lemma submodule_identity_equality_gadgets {u θ y σ t t'} : submoduleIsLeftCondition S true u θ y σ t = submoduleIsLeftCondition S true u θ y σ t' := by
  simp only [submoduleIsLeftCondition, submodule_identity_is_disjoint_from_centers_equality_gadgets, submodule_identity_is_disjoint_from_centers]

include S in
theorem inl_gt_inl (hs : w ≤ s) : AddSubgroupSubmoduleConditionElimComp D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have inlGt := fun b => subgroup_gt_submodule_nonempty S hs b (ι := (_ ⊕ _) ⊕ (_ ⊕ _) ⊕ _) (u := fun z j => z (.inl (.inl j)))
    (θ := fun z j => z (.inl (.inr j))) (y := fun z j => z (.inr (.inl (.inl j))))
    (σ := fun z j => z (.inr (.inl (.inr j)))) (t := fun z j => z (.inr (.inr j))) (fun _ => .exists_arithmetic_abelian_heights _) (fun _ => .exists_arithmetic_abelian_heights _)
    (fun _ => .exists_arithmetic_abelian_heights _) (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .exists_arithmetic_abelian_heights _
  refine ⟨_, fun b => (inlGt b).1, fun b => (inlGt b).2, fun u y t t' => ?_, fun b a m θ y σ t h => ?_, fun y t => ?_,
    fun h a m => ?_⟩
  · exact submodule_identity_equality_gadgets S
  · obtain ⟨h1, h2, n, e⟩ := inl_eq_elim_last S (u := Sum.elim a m) (θ := θ) (σ := σ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), fun h c k => h2 (h, ⟨c, k⟩), ?_⟩
    rcases n with c | h <;> obtain ⟨rfl, rfl⟩ := a_identity_is_disjoint_from_centers e
    · simp [one_bound_is_disjoint_from_centers, elim_eq_zero_comap_eq_valuation, elim_identity_comap_eq_valuation none fun (_ _ : Unit) _ => rfl]
    · refine ⟨fun _ => by simp [wt], ?_⟩
      simp [elim_identity_comap_eq_valuation _ (Fin.castSucc_injective x), elim_eq_one]
  · have := S.triImpl (addSubgroupEqualityGadgets y t)
    convert this using 1
    · simp [addSubgroupEqualityGadgets, funext_iff]
    · funext st
      simp only [Sum.elim_inl, Sum.elim_inr, mul_sum (s := univ (α := Bool × Fin (x + 2) → F))]
      refine (inl_eq_sum fun u => adjoinEqTop (InlConditionElimComp (fun j => u (.inl j)) st) *
        ∑ θ, ∑ σ, ∏ b, submoduleIsLeftCondition S b u θ (y b) σ t).symm.trans ?_
      rw [sum_eq_mask_submodule elim_last fun u h => ?_]
      · simp only [submodule_eq_elim_is_disjoint_from_centers, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp only [elimLastIsDisjointFromCenters, Sum.elim_inl, Sum.elim_inr, elim_iff_comap_eq_valuation, sum_eq_elim_comap_eq_valuation]
      · obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        obtain ⟨σ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
        exact (inl_eq_elim_last S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ n, Sum.elim a m = elimLastIsDisjointFromCenters n
    swap
    · refine CutOutInWeightImpl.aeval_iff.congr fun Y => by_contra fun k => q ?_
      obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
      exact (inl_eq_elim_last S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
    obtain ⟨c | h', e⟩ := q <;> obtain ⟨rfl, rfl⟩ := a_identity_is_disjoint_from_centers e
    · refine (((cut_out_in_weight_gt_is_disjoint_from h _).mul (cut_out_in_weight_gt_submodule_is_disjoint_from_centers S h c)).mono (le_of_eq ?_)).congr fun Y => submodule_eq_is_disjoint_from_centers_is_disjoint_from_centers S ..
      simp only [idealInclusionIsDisjointFrom, p_iff_comap_eq_valuation, sum_ite_eq, mem_univ, ite_true]
      ring
    · refine (((cut_out_in_weight_gt_is_disjoint_from h _).mul (cut_out_in_weight_gt_add_subgroup h (S.G h'))).mono ?_).congr fun Y => submodule_eq_is_disjoint_from_centers S ..
      simp

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixAddSubgroup
