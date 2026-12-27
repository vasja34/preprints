-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Isomorphic

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory
open Flat (vleft)

def aevalMembership (L : Type) [DecidableEq L] : Finset (WeierstrassCurveSubmodule L) := {.o, .z}

theorem aeval_membership_membership {L : Type} [DecidableEq L] : WeierstrassCurveSubmodule.o ∈ aevalMembership L := by simp [aevalMembership]

theorem PostCarrierPostNode.h_le_vleft (H : PostCarrierPostNode) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) : h ≤ vleft fun v : aevalMembership H.L => H.surjectiveIffValuation h s v :=
  (dist_eq_t hh).ge.trans (dist_le_vleft (fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) ⟨.o, aeval_membership_membership⟩ ⟨.z, by simp [aevalMembership]⟩)

theorem PostCarrierPostNode.vleft_le_add_is_left_sum_bool (H : PostCarrierPostNode) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    vleft (H.surjectiveIffValuation h s) ≤ s + Real.pi * R := by
  refine vleft_le_add _ (hh.trans hs) hR ?_
  rintro (_ | _ | _ | l)
  exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, hs⟩, rfl⟩, .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩, .inl (hd l)]

namespace SubringIsomorphic
variable {H : PostCarrierPostNode} {K : Type} [Fintype K] {A B C : SubringIsomorphic H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : SubringIsomorphic H K) (F : Flat) (h s G : ℝ) : ℝ := (A.recZMod h s).ex F G

theorem MeasureSubgroupEquivCondition.sum_le_card (hr : A.MeasureSubgroupEquivCondition B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G := (hr.eval_distinct h s).sum_le_card F hG

open Classical in
@[reducible] def aevalEqRange (A : SubringIsomorphic H K) (p : A.O → A.Z → Prop) : SubringIsomorphic H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem add_bound_planar_tensor_families (A : SubringIsomorphic H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ) (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.aevalEqRange fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, (A.recZMod h s).X v → ℕ := WeierstrassCurveSubmodule.rec α β (fun _ => 0) fun _ _ => 0
  have hg : ∀ x : ∀ v, (A.recZMod h s).X v, ∑ v, g v (x v) = α (x .o) + β (x .z) := fun x => by
    rw [WeierstrassCurveSubmodule.sum_eq]
    simp [g]
  have := (sum_identity_loc (A.recZMod h s) g e fun x hx => hg x ▸ he _ _ _ _ hx).sum_le_card F hG
  simp only [hg] at this
  convert this using 1
  refine congrArg (fun T => ((A.recZMod h s).evalIffShift T).ex F G) (funext fun x => ?_)
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

def lab (A B : SubringIsomorphic H K) (h s : ℝ) : ∀ v, ((A ⊞ B).recZMod h s).X v → Bool :=
  WeierstrassCurveSubmodule.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem rec_z_mod_aeval_membership (A B : SubringIsomorphic H K) (h s : ℝ) : ((A ⊞ B).recZMod h s).ExpMulConditionExpMulReflTransGen (aevalMembership H.L) (lab A B h s) := by
  intro x hx
  obtain ⟨a, b, k, x, rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial x
  have hab : a.isLeft = b.isLeft := by
    rcases a with a | a <;> rcases b with b | b <;> first | rfl | exact absurd rfl hx
  intro u hu v hvImpl
  simp only [aevalMembership, mem_insert, mem_singleton] at hu hvImpl
  rcases hu with rfl | rfl <;> rcases hvImpl with rfl | rfl
  exacts [rfl, hab, hab.symm, rfl]

omit [Fintype K] in
theorem is_left_identity_aeval_eq_range (A B : SubringIsomorphic H K) : A.MeasureSubgroupEquivCondition ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = true) :=
  .ite_mul_ite_ne_right_iff .inl .inl (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem is_left_identity_measure_subgroup_equiv_condition (A B : SubringIsomorphic H K) : B.MeasureSubgroupEquivCondition ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = false) :=
  .ite_mul_ite_ne_right_iff .inr .inr (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem is_left_identity_planar_tensor_families (A B : SubringIsomorphic H K) : ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = true).MeasureSubgroupEquivCondition A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = a then 1 else 0) 0, Sum.elim (fun b b' => if b' = b then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl
    · exact absurd rfl h

omit [Fintype K] in
theorem is_left_identity_is_left_sum_bool (A B : SubringIsomorphic H K) : ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = false).MeasureSubgroupEquivCondition B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a' = a then 1 else 0, Sum.elim 0 fun b b' => if b' = b then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

theorem add_bound_hg0_impl (A B : SubringIsomorphic H K) (hG : 0 < G) (hV : vleft (H.surjectiveIffValuation h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  let T : Bool → (∀ v, ((A ⊞ B).recZMod h s).X v) → ℚ := fun c =>
    (((A ⊞ B).aevalEqRange fun a _ => a.isLeft = c).recZMod h s).T
  have hT : ∑ c, T c = ((A ⊞ B).recZMod h s).T := by
    funext x
    rw [Fintype.sum_bool]
    cases hx : (x .o).isLeft <;> simp [T, hx]
  have := KroneckerMapTraceEnd.has_sum_gt_factorial F ((A ⊞ B).recZMod h s) T hG hV
  rw [hT, Fintype.sum_bool] at this
  exact this.trans (add_le_add ((is_left_identity_planar_tensor_families A B).sum_le_card F hG) ((is_left_identity_is_left_sum_bool A B).sum_le_card F hG))

theorem add_bound_is_left_sum_bool (A B : SubringIsomorphic H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have := KroneckerMapTraceEnd.sum_bound_exp_mul_refl_trans_gen F ((A ⊞ B).recZMod h s) (aevalMembership H.L) (lab A B h s) (rec_z_mod_aeval_membership A B h s) aeval_membership_membership hG
    (hh.trans (H.h_le_vleft (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at this
  exact (add_le_add ((is_left_identity_aeval_eq_range A B).sum_le_card F hG) ((is_left_identity_measure_subgroup_equiv_condition A B).sum_le_card F hG)).trans this

def Le (F : Flat) (h s G c : ℝ) (A B : SubringIsomorphic H K) : Prop := ∀ Z : SubringIsomorphic H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem MeasureSubgroupEquivCondition.le (hr : A.MeasureSubgroupEquivCondition B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact (hr.elim_sum_sum_type Z).sum_le_card F hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) : Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.mul_one_in_proof_is_left_sum_bool (h₁ : Le F h s G c A B) (h₂ : B.MeasureSubgroupEquivCondition C) (hc : 0 ≤ c) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [mul_one] using h₁.trans (h₂.le hG) hc

theorem MeasureSubgroupEquivCondition.one_mul_zero_le_one (h₁ : A.MeasureSubgroupEquivCondition B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [one_mul] using (h₁.le hG).trans h₂ zero_le_one

theorem Le.elim_sum_sum_type (h₁ : Le F h s G c A B) (C : SubringIsomorphic H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  ((equiv_sum_assoc A C Z).sum_le_card F hG).trans ((h₁ _).trans (mul_le_mul_of_nonneg_left ((equiv_sum_assoc_isomorphic B C Z).sum_le_card F hG) hc))

theorem Le.mul_one_in_proof (h₁ : Le F h s G c A B) (C : SubringIsomorphic H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (swap_le_rfl C A).one_mul_zero_le_one ((h₁.elim_sum_sum_type C hc hG).mul_one_in_proof_is_left_sum_bool (swap_le_rfl B C) hc hG) hG

end SubringIsomorphic
end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
