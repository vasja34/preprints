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

variable [Val] {D i x x' w s : ℕ} {p : AddMonoidAlgebraData} {ι : Type}

def addSubgroupAdditiveSubgroups (y : Bool × Bool × AddSubgroupInProof x' w → F) : Fin 4 → AddSubgroupInProof x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def submoduleNone (S : SubalgebraExtendSupp D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × AddSubgroupInProof x' w → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def submoduleAdditiveSubgroups (S : SubalgebraExtendSupp D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × AddSubgroupInProof x' w → F) : SubmoduleAddMonoidAlgebraFrame :=
  cond b (adjoinEqTop (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : SubalgebraExtendSupp D i p x' w s)

lemma subgroup_gt_submodule_additive_subgroups [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × AddSubgroupInProof x' w → F} (hz : ∀ k, CompCondition (z · k))
    (hy : ∀ k, CompCondition (y · k)) : SubgroupValLeftNeZeroOfMul D i ((2 * x' + 3) * s) fun u => submoduleNone S c b (z u) (y u) := by
  have k : ∀ (v : Fin 4) (e : Bool), SubgroupValLeftNeZeroOfMul D i s fun u : ι ⊕ AddSubgroupInProof (x' + 1 - c) w → F =>
      S.P c v (fun k => z (fun j => u (.inl j)) (none, k)) (fun q => y (fun j => u (.inl j)) (e, q))
        (fun q => z (fun j => u (.inl j)) (some (e, q.1), q.2)) fun q => u (.inr q) := fun v e =>
    S.addSubgroupIsDisjointFromCenters c v (fun _ => (hz _).support_eq_algebra_map _) (fun _ => (hy _).support_eq_algebra_map _) (fun _ => (hz _).support_eq_algebra_map _) fun _ => .exists_arithmetic_abelian_heights _
  refine ((k (cond b 1 0) false).mul (k (cond b 2 3) true)).mpr_in_proof.mono ?_ fun _ => rfl
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le ..) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma subgroup_gt_submodule_equality_gadgets (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × AddSubgroupInProof x' w → F} (hz : ∀ k, CompCondition (z · k)) (hy : ∀ k, CompCondition (y · k)) :
    SubgroupValLeftNeZeroOfMul D i ((2 * x' + 3) * s) fun u => submoduleAdditiveSubgroups S h b (z u) (y u) := by
  cases b
  · refine (S.subgroup_gt h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, hz _, hz _, hy _]
  · refine (SubgroupValLeftNeZeroOfMul.fderiv_bound (submodule_gt_lie_subalgebra_lie_span hz fun _ => hy _)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * x') hs]

lemma sum_identity_additive_subgroups {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2),
    fun q => z (some (true, q.1), q.2)), fun u q => q.1.elim (u.1 q.2) fun a => cond a.1 u.2.2 u.2.1 (a.2, q.2),
    fun z => funext ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  rintro ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl

lemma submodule_eq_add_subgroup_equality_gadgets (c : Fin (x' + 1)) (y : Bool × Bool × AddSubgroupInProof x' w → F) :
    ∑ z, ∏ b, submoduleNone S c b z (fun q => y (b, q)) = hat S.P c (addSubgroupAdditiveSubgroups y) := by
  rw [hat, ← sum_identity_additive_subgroups]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm, submoduleNone, submoduleNone, Fintype.sum_mul_sum]
  refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  simp only [addSubgroupAdditiveSubgroups, cond, Matrix.cons_val]
  ring

lemma submodule_eq_add_subgroup_additive_subgroups (h : Bool) (y : Bool × Bool × AddSubgroupInProof x' w → F) :
    ∑ z, ∏ b, submoduleAdditiveSubgroups S h b z (fun q => y (b, q)) = S.G h (addSubgroupAdditiveSubgroups y) := by
  simp only [Fintype.prod_bool, submoduleAdditiveSubgroups, cond, sum_identity_bool]
  rfl

lemma sum_identity_equality_gadgets {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → SubmoduleAddMonoidAlgebraFrame) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1), fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

lemma cut_out_in_weight_gt_add_subgroup_equality_gadgets (P : MatrixSubmoduleGoodFailData x' w) (c : Fin (x' + 1)) : CutOutInWeightImpl (fun q : Bool × Bool × AddSubgroupInProof x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (addSubgroupAdditiveSubgroups y) := by
  refine ((cut_out_in_weight_gt_sum fun θ => cut_out_in_weight_gt_sum fun t₀ => cut_out_in_weight_gt_sum fun t₁ =>
    (cut_out_in_weight_gt_equality_gadgets (fun q => (false, false, q)) (fun q => (true, false, q)) false (fun _ => rfl) (fun _ => rfl)
      fun X₀ X₁ => ∑ f, P c 0 θ X₀ f t₀ * P c 1 θ X₁ f t₁).mul
    (cut_out_in_weight_gt_equality_gadgets (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => ∑ f, P c 2 θ X₂ f t₁ * P c 3 θ X₃ f t₀)).mono (le_of_eq ?_)).congr fun y => ?_
  · simp [Nat.cast_sub c.2.le]; ring
  · refine sum_congr rfl fun θ _ => (sum_identity_equality_gadgets _).trans ?_
    simp only [Fintype.sum_mul_sum, mul_assoc]
    rfl

lemma cut_out_in_weight_gt_add_subgroup_additive_subgroups (G : (Fin 4 → AddSubgroupInProof x' w → F) → SubmoduleAddMonoidAlgebraFrame) : CutOutInWeightImpl (fun q : Bool × Bool × AddSubgroupInProof x' w => q.2.1) (2 * (x' * w))
    fun y => G (addSubgroupAdditiveSubgroups y) :=
  (cut_out_in_weight_gt_comap_eq_valuation (fun q : Bool × AddSubgroupInProof x' w => (q.1, false, q.2)) false (fun _ => rfl) fun u =>
    cut_out_in_weight_gt_equality_gadgets (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => G ![fun q => u (false, q), fun q => u (true, q), X₂, X₃]).mono (by simp)

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def elimInlAdditiveSubgroups : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => elimComapEqValuation none (e c)) fun h => elimComapEqValuation (some h) e'
lemma elim_inl_eq_add (c) : wt (elimInlAdditiveSubgroups e e' (.inl c)) = 2 * c + 1 := by
  simp [elimInlAdditiveSubgroups, elim_identity_comap_eq_valuation none (e c).injective, elim_eq_zero_comap_eq_valuation]
lemma elim_inl_injective : (elimInlAdditiveSubgroups e e').Injective := by
  rintro (c | h) (c' | h') k
  · have := (elim_inl_eq_add e e' c).symm.trans ((congrArg wt k).trans (elim_inl_eq_add e e' c'))
    exact congrArg _ (Fin.ext (by omega))
  · cases t_identity_comap_eq_valuation k
  · cases t_identity_comap_eq_valuation k
  · cases t_identity_comap_eq_valuation k; rfl

def submoduleAdditiveSubgroupsEqualityGadgets (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × AddSubgroupInProof x' w → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (IsLeftCondition a θ) * comapEqValuation (elimInlAdditiveSubgroups e e') a
    (Sum.elim (fun c => submoduleNone S c b (inrComapEqValuation (e c) θ) y) fun h => submoduleAdditiveSubgroups S h b (inrComapEqValuation e' θ) y)

lemma submodule_eq_elim_additive_subgroups (m) (y : Bool × Bool × AddSubgroupInProof x' w → F) :
    ∑ θ, ∏ b, submoduleAdditiveSubgroupsEqualityGadgets S e e' b (elimInlAdditiveSubgroups e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (addSubgroupAdditiveSubgroups y)) (S.G · (addSubgroupAdditiveSubgroups y)) := by
  simp only [submoduleAdditiveSubgroupsEqualityGadgets, mask_submodule_identity (elim_inl_injective e e'), prod_mul_distrib, prod_identity, forall_const]
  rcases m with c | h
  · exact (elim_eq_sum none (e c).injective fun z => ∏ b, submoduleNone S c b z fun q => y (b, q)).trans (submodule_eq_add_subgroup_equality_gadgets ..)
  · exact (elim_eq_sum (some h) e'.injective fun z => ∏ b, submoduleAdditiveSubgroups S h b z fun q => y (b, q)).trans (submodule_eq_add_subgroup_additive_subgroups ..)

lemma elim_inl_identity {b a θ y} (h : submoduleAdditiveSubgroupsEqualityGadgets S e e' b a θ y ≠ 0) : IsLeftCondition a θ ∧ ∃ m, a = elimInlAdditiveSubgroups e e' m :=
  ⟨prod_identity_indep (left_ne_zero_of_mul h), a_eq_mask_submodule (right_ne_zero_of_mul h)⟩
lemma a_eq_elim_inl {a} {y : Bool × Bool × AddSubgroupInProof x' w → F}
    (h : ∑ θ, ∏ b, submoduleAdditiveSubgroupsEqualityGadgets S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = elimInlAdditiveSubgroups e e' m :=
  let ⟨_, _, k⟩ := exists_ne_zero_of_sum_ne_zero h
  (elim_inl_identity S e e' (fun q => k (prod_eq_zero (mem_univ false) q))).2
end

include S in
theorem embedding_nonempty_of_card_le_additive_subgroups (hx : x' ≤ x) (hs : w ≤ s) : AddSubgroupSubmoduleCondition D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e := fun c : Fin (x' + 1) => (Function.Embedding.nonempty_of_card_le (α := Option (Bool × Fin c))
    (β := Fin (2 * x + 1)) (by simp; omega)).some
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin x') (β := Fin (2 * x + 1)) (by simp; omega)
  have inlGt : ∀ b, SubgroupValLeftNeZeroOfMul D i (1000 * (x + 2) ^ 2 * (s + 1)) fun u : (_ ⊕ _) ⊕ _ → F => submoduleAdditiveSubgroupsEqualityGadgets S e e' b
      (fun j => u (.inl (.inl j))) (fun q => u (.inl (.inr q))) fun q => u (.inr q) := fun b => by
    refine ((subgroup_gt_comap_eq_valuation (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .exists_arithmetic_abelian_heights _).mul (subgroup_gt_mask_submodule (s := (2 * x' + 3) * s) (fun _ => .exists_arithmetic_abelian_heights _)
      ?_)).mono ?_ fun _ => rfl
    · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [subgroup_gt_submodule_additive_subgroups S hs c b (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .exists_arithmetic_abelian_heights _,
        subgroup_gt_submodule_equality_gadgets S hs h b (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .exists_arithmetic_abelian_heights _]
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s +
            ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]
  refine ⟨_, fun b => (inlGt b).1, fun b => (inlGt b).2, fun b a θ y h => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨h1, m, rfl⟩ := elim_inl_identity S e e' (a := a) (θ := θ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), ?_⟩
    rcases m with c | h
    exacts [(elim_eq_zero_comap_eq_valuation _).trans_le zero_le_one, (elim_eq_one ..).le]
  · have := S.triImpl (addSubgroupAdditiveSubgroups y)
    convert this using 1
    · simp [addSubgroupAdditiveSubgroups, funext_iff]
    · funext t
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_eq_mask_submodule (elim_inl_injective e e') fun a h => a_eq_elim_inl S e e' (right_ne_zero_of_mul h)]
      simp only [submodule_eq_elim_additive_subgroups, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp only [elimInlAdditiveSubgroups, Sum.elim_inl, Sum.elim_inr, elim_iff_comap_eq_valuation, sum_eq_elim_comap_eq_valuation]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ m, a = elimInlAdditiveSubgroups e e' m
    swap
    · exact CutOutInWeightImpl.aeval_iff.congr fun y => by_contra fun k => q (a_eq_elim_inl S e e' k)
    obtain ⟨c | h, rfl⟩ := q
    · refine ((cut_out_in_weight_gt_add_subgroup_equality_gadgets S.P c).mono (le_of_eq ?_)).congr fun y => submodule_eq_elim_additive_subgroups ..
      rw [elim_inl_eq_add, show hvImpl (elimInlAdditiveSubgroups e e' (.inl c)) = 0 from elim_eq_zero_comap_eq_valuation _]
      push_cast; ring
    · refine ((cut_out_in_weight_gt_add_subgroup_additive_subgroups (S.G h)).mono ?_).congr fun y => submodule_eq_elim_additive_subgroups ..
      have h1 : hvImpl (elimInlAdditiveSubgroups e e' (.inr h)) = 1 := elim_eq_one ..
      have h2 : wt (elimInlAdditiveSubgroups e e' (.inr h)) = _ := elim_identity_comap_eq_valuation _ e'.injective
      have h3 : (x' : ℝ) * w ≤ x * w := by gcongr
      rw [h2, elim_eq_one, h1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      nlinarith [w.cast_nonneg (α := ℝ)]

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixAddSubgroup
