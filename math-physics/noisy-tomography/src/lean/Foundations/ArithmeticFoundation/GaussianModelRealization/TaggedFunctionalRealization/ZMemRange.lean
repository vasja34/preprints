-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.TagMatrixIccData
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mvPolynomialEqLam (ξ e : E) (y : ℝ) : E := ξ + y • e

abbrev PreorderSubMonotoneTagData.zMemRange {r : CardMonoCondition E E} (ρ : PreorderSubMonotoneTagData r) (e : E) (b : ℝ) (a : Tag E) : ρ.Sub Unit :=
  ρ.aevalEqRange ⟨0, 0⟩ (mvPolynomialEqLam a.c e) a.h b

namespace PreorderSubMonotoneTagData
variable {r : CardMonoCondition E E} (ρ : PreorderSubMonotoneTagData r)

private theorem part_bound (e : E) (b : ℝ) (a : Tag E) {y : ℝ} (hy : 0 ≤ y) :
    ρ.zMemRange e b a ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.is_glb_eq_mul _ _ _ _).1 ⟨y, hy, rfl⟩

private theorem x_bound_z_mem_range {e : E} {b : ℝ} {a : Tag E} {X : ρ.Sub Unit}
    (hX : ∀ y, 0 ≤ y → X ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩) : X ≤ ρ.zMemRange e b a :=
  (ρ.is_glb_eq_mul _ _ _ _).2 fun _ ⟨y, hy, hA⟩ => hA ▸ hX y hy

private theorem le_sup_right_le_z_mem_range (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.zMemRange e b a :=
  ρ.x_bound_z_mem_range fun _ _ => le_sup_right

private theorem part_bound_le_rfl_le (e : E) (b : ℝ) (a : Tag E) : ρ.zMemRange e b a ≤ ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.part_bound e b a le_rfl

private theorem add_bound_private (e : E) (b : ℝ) (a : Tag E) :
    ρ.zMemRange e b a ≤ ρ.U ⟨a.c + e, a.h - b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.part_bound e b a zero_le_one

private theorem antitone_gt_z_mem_range (e : E) (a : Tag E) : Antitone fun b => ρ.zMemRange e b a :=
  fun _ _ hb => ρ.univ_in_proof_reindex _ _ le_rfl hb

private theorem rel_distinct_z_mem_range (e : E) (a : Tag E) (b b' : ℝ) : ρ.M.rel (ρ.zMemRange e b a) (ρ.zMemRange e b' a) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.rel_bound_rel_inf_comm (ρ.part_bound_le_rfl_le e b a) (ρ.le_sup_right_le_z_mem_range e b' a))
  rw [ρ.M.rel_identity, ρ.rel_eq_enn_real_reindex]
  exact ENNReal.ofReal_ne_top

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem low_identity_comap_submodule (k : Tag E) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [low]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem le_sup_mem_univ_le_read_gt {ι : Type} [Fintype ι] (a : ι → Tag E) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  le_sup (f := ρ.U ∘ a) (mem_univ i)
end PreorderSubMonotoneTagData

namespace TagMatrixIccData
variable {r : CardMonoCondition E E} (h : TagMatrixIccData r) (ρ : PreorderSubMonotoneTagData r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

private theorem rel_eq_enn_real_private (ξ ζ : E) (c d : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩) (ρ.K ⟨ζ, d⟩) = ENNReal.ofReal (Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2)) := by
  rw [ρ.rel_eq_enn_real_reindex, h.ack_membership_eq_exp]

private theorem e_nn_real_of_real_zero_gt {α : Type} {l : Filter α} {ξ ζ : α → E} {c d : α → ℝ}
    (hl : Tendsto (fun x => c x - d x + ‖ξ x - ζ x‖ ^ 2 / 2) l atBot) :
    ρ.M.CondSuccCondition l (fun x => ρ.U ⟨ξ x, c x⟩) fun x => ρ.K ⟨ζ x, d x⟩ := by
  simpa only [MeasuredSubmoduleSystem.CondSuccCondition, h.rel_eq_enn_real_private ρ, ENNReal.ofReal_zero, Function.comp_apply] using
    ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hl)

private theorem at_top_gt_inf (e : E) (b : ℝ) (a : Tag E) {x : ℝ} (hx : 0 < x) {Y : Finset ℝ}
    (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ x) :
    ρ.M.CondSuccCondition atTop
      (fun R : ℝ => (ρ.U a ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨a.c + x • e, a.h - x * b⟩ ⊔ ρ.K ⟨0, -R⟩))
      fun _ => Y.inf fun y => ρ.U ⟨mvPolynomialEqLam a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  refine .inf_gt fun y hy => ?_
  have hθ : y / x ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (hY y hy).1 hx.le, (div_le_one hx).2 (hY y hy).2⟩
  have hc : (1 - y / x) • a.c + (y / x) • (a.c + x • e) = mvPolynomialEqLam a.c e y := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hx.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul, mvPolynomialEqLam]
  have hh : (1 - y / x) * a.h + y / x * (a.h - x * b) = a.h - y * b := by field_simp; ring
  have hC := h.tendsto_gt_rel_tag_matrix_icc_data ρ a.c (a.c + x • e) a.h (a.h - x * b) hθ fun _ : Unit => ⟨0, 0⟩
  rw [hc, hh, ρ.low_identity_comap_submodule] at hC
  have hK : ρ.M.CondSuccCondition atTop (fun R : ℝ => ρ.K ⟨0, -R⟩) fun _ => ρ.U ⟨mvPolynomialEqLam a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .lam_in_proof_left_mem_icc_dist_comm ((eventually_ge_atTop 0).mono fun R hR => le_sup_of_le_right (ρ.monotoneMvPolynomialIdentity ⟨rfl, neg_nonpos.2 hR⟩))
  refine (hK.deg_bound_in_proof hC).mono (.of_forall fun R => ?_) (.of_forall fun _ => le_rfl)
  rw [inf_comm _ (_ ⊔ ρ.U _), ← sup_inf_assoc_of_le _ (le_inf le_sup_right le_sup_right)]
  refine le_inf (inf_le_left.trans (sup_le ?_ le_sup_left)) le_rfl
  exact le_sup_of_le_right le_sup_left

theorem le_antisymm_sup_le_eq_z_mem_range (e : E) (b : ℝ) (a : Tag E) : ρ.zMemRange e b a ⊔ ρ.zMemRange (-e) (-b) a = ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  refine le_antisymm (sup_le (ρ.part_bound_le_rfl_le _ _ _) (ρ.part_bound_le_rfl_le _ _ _))
    (sup_le (ρ.M.a_le_b_rel_inf_comm fun ε hε => ?_) (le_sup_of_le_left (ρ.le_sup_right_le_z_mem_range _ _ _)))
  obtain ⟨Y, hY, hPowEqByTaggedFunctionalRealization⟩ := ρ.rel_bound_reindex ⟨0, 0⟩ (mvPolynomialEqLam a.c e) a.h b (ENNReal.half_pos hε.ne')
  obtain ⟨Z, hZImpl, hPowEqByZMemRange⟩ := ρ.rel_bound_reindex ⟨0, 0⟩ (mvPolynomialEqLam a.c (-e)) a.h (-b) (ENNReal.half_pos hε.ne')
  obtain ⟨x₀, hx₀⟩ := (Y ∪ Z).bddAbove
  have hx : 0 < max x₀ 1 := lt_max_of_lt_right one_pos
  have algebraMapReadGt := ((h.at_top_gt_inf ρ e b a hx fun y hy =>
      ⟨hY y hy, le_max_of_le_left (hx₀ (mem_union_left _ hy))⟩).submodule_eq_top
    (h.at_top_gt_inf ρ (-e) (-b) a hx fun y hy =>
      ⟨hZImpl y hy, le_max_of_le_left (hx₀ (mem_union_right _ hy))⟩)).mono (A := fun _ => ρ.U a)
    (.of_forall fun R => by
      simpa only [ρ.low_identity_comap_submodule, smul_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
        h.low_bound_tag_matrix_icc_data ρ a.c (max x₀ 1 • e) a.h (max x₀ 1 * b) fun _ : Unit => ⟨0, -R⟩)
    (.of_forall fun _ => le_rfl)
  refine (ρ.M.rel_bound_enn_real (ρ.M.e_real_le_deg algebraMapReadGt) _).trans ((ρ.M.rel_bound_ideal_mv_power_series _ _ _ _).trans ?_)
  exact (add_le_add hPowEqByTaggedFunctionalRealization hPowEqByZMemRange).trans_eq (ENNReal.add_halves ε)

private theorem at_top_gt_mul (e : E) {b m : ℝ} (hm : m < b) (a : Tag E) {S : ℝ → ρ.Sub Unit}
    (hS : ∀ y, ρ.U ⟨a.c + y • e, a.h - y * b⟩ ≤ S y) :
    ρ.M.CondSuccCondition atTop (fun _ => ρ.zMemRange e b a) fun y => S y ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hK : ρ.M.CondSuccCondition atTop (fun y : ℝ => ρ.U ⟨a.c + y • e, a.h - y * b⟩) fun y => ρ.K ⟨y • e, -(y * m)⟩ := by
    refine h.e_nn_real_of_real_zero_gt ρ ?_
    have hlinImpl : Tendsto (fun y : ℝ => y * (m - b) + (a.h + ‖a.c‖ ^ 2 / 2)) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hm))
    refine hlinImpl.congr fun y => ?_
    rw [add_sub_cancel_right]
    ring
  exact (((MeasuredSubmoduleSystem.CondSuccCondition.lam_in_proof_left_mem_icc_dist_comm (.of_forall hS)).inf_idem_gt hK).submodule_eq_top (.lam_in_proof_left_mem_icc_dist_comm (.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun _ hy => ρ.part_bound e b a hy) (.of_forall fun _ => le_rfl)

private theorem at_top_gt_z_mem_range (e : E) {b m b' : ℝ} (hm : m < b) (hm' : b' < m) (a₀ : Tag E) (a : ι → Tag E)
    (a' : κ → Tag E) :
    ρ.M.CondSuccCondition atTop (fun y : ℝ => (ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ univ.sup fun i => ρ.zMemRange e b (a i)) ⊓
      univ.sup fun k => ρ.zMemRange (-e) (-b') (a' k)) fun _ => ρ.K ⟨0, 0⟩ := by
  let s (y : ℝ) : Option (ι ⊕ κ) → Tag E := fun o => o.elim a₀
    (Sum.elim (fun i => ⟨(a i).c + y • e, (a i).h - y * b⟩) fun k => ⟨(a' k).c + y • -e, (a' k).h - y * -b'⟩)
  have h₀ : ρ.M.CondSuccCondition atTop (fun y : ℝ => ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩)
      fun y => ρ.high (s y) ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .lam_in_proof_left_mem_icc_dist_comm (.of_forall fun y => le_sup_of_le_left (inf_le_inf_right _ (ρ.le_sup_mem_univ_le_read_gt (s y) none)))
  have hP := h₀.deg_bound_in_proof (.sup_gt (s := univ) fun i _ =>
    h.at_top_gt_mul ρ e hm (a i) fun y => ρ.le_sup_mem_univ_le_read_gt (s y) (some (.inl i)))
  have hQ := MeasuredSubmoduleSystem.CondSuccCondition.sup_gt (s := univ) fun k _ =>
    h.at_top_gt_mul ρ (-e) (neg_lt_neg hm') (a' k) fun y => ρ.le_sup_mem_univ_le_read_gt (s y) (some (.inr k))
  refine (hP.degree_of_le_n hQ).trans (.lam_in_proof_left_mem_icc_dist_comm (.of_forall fun y => ?_))
  simpa only [zero_add, zero_sub, smul_neg, mul_neg, neg_neg] using h.add_bound_tagged_functional_realization ρ 0 (y • e) 0 (y * m) (s y)

theorem univ_bound_z_mem_range (e : E) {b b' : ℝ} (hb : b' < b) (a : ι → Tag E) (a' : κ → Tag E) :
    (univ.sup fun i => ρ.zMemRange e b (a i)) ⊓ (univ.sup fun k => ρ.zMemRange (-e) (-b') (a' k)) ≤ ρ.K ⟨0, 0⟩ := by
  obtain ⟨m, hm', hm⟩ := exists_between hb
  exact ρ.M.e_real_le_deg ((h.at_top_gt_z_mem_range ρ e hm hm' ⟨0, 0⟩ a a').mono
    (.of_forall fun _ => inf_le_inf_right _ le_sup_right) (.of_forall fun _ => le_rfl))

theorem is_glb_identity_matrix_le (e : E) (b : ℝ) (a a' : Tag E) : ρ.zMemRange e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ≤ ρ.zMemRange e b a' := by
  refine (ρ.is_glb_identity h.matrixTagMatrixIccData _ _ _ _).2 ?_
  rintro _ ⟨b₀, hb₀, rfl⟩
  refine ρ.M.a_le_b_rel_inf_comm fun ε hε => ?_
  obtain ⟨u, v, hu, huv, hvImpl, hε'⟩ :=
    ρ.M.s_le_rel (ρ.antitone_gt_z_mem_range e a') hb₀ (ρ.rel_distinct_z_mem_range e a' b₀ b) hε
  have hind : (ρ.zMemRange e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ⊔ ρ.zMemRange e v a') ⊓ ρ.zMemRange (-e) (-u) a' ≤ ρ.zMemRange e v a' := by
    have := h.univ_bound_z_mem_range ρ e huv ![a, a'] fun _ : Unit => a'
    simp only [univ_fin2, sup_insert, sup_singleton, univ_unique, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact ((inf_le_inf_right _ (sup_le_sup_right (inf_le_left.trans (ρ.antitone_gt_z_mem_range e a hvImpl)) _)).trans this).trans
      (ρ.le_sup_right_le_z_mem_range _ _ _)
  refine (ρ.M.rel_bound _ (ρ.antitone_gt_z_mem_range e a' (hu.trans huv.le))).trans
    ((ρ.M.rel_bound_to_submodule_system (inf_le_right.trans (h.le_antisymm_sup_le_eq_z_mem_range ρ e u a').ge) (ρ.antitone_gt_z_mem_range e a' huv.le)).trans ?_)
  rwa [ρ.M.rel_eq_zero_of_le hind, add_zero]

theorem add_bound_z_mem_range (ξ η : E) (c a b : ℝ) :
    ρ.zMemRange ξ a ⟨0, c⟩ ⊓ ρ.zMemRange η b ⟨0, c⟩ ≤ ρ.zMemRange (ξ + η) (a + b) ⟨0, c⟩ := by
  refine ρ.x_bound_z_mem_range fun y hy => ?_
  calc ρ.zMemRange ξ a ⟨0, c⟩ ⊓ ρ.zMemRange η b ⟨0, c⟩
      ≤ ρ.zMemRange η b ⟨0, c⟩ ⊓ (ρ.U ⟨0 + y • ξ, c - y * a⟩ ⊔ ρ.K ⟨0, 0⟩) :=
        le_inf inf_le_right (inf_le_left.trans (ρ.part_bound ξ a ⟨0, c⟩ hy))
    _ ≤ ρ.zMemRange η b ⟨0 + y • ξ, c - y * a⟩ := h.is_glb_identity_matrix_le ρ η b _ _
    _ ≤ ρ.U ⟨0 + y • ξ + y • η, c - y * a - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := ρ.part_bound η b _ hy
    _ = _ := by rw [smul_add, mul_add, add_assoc, sub_sub]

theorem tendsto_gt_rel_z_mem_range (e : E) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    Tendsto (fun y : ℝ => ρ.M.rel (ρ.U ⟨0, c⟩ ⊓ ρ.K ⟨y • e, -(y * b')⟩) (ρ.zMemRange e b ⟨0, c⟩)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, hvImpl, hε'⟩ := ρ.M.s_le_rel (ρ.antitone_gt_z_mem_range e ⟨0, c⟩) hb
    (ρ.rel_distinct_z_mem_range e _ b b') (ENNReal.half_pos hε.ne')
  obtain ⟨m, hum, algebraMapZMemRange⟩ := exists_between huv
  have hind := h.at_top_gt_z_mem_range ρ e algebraMapZMemRange hum ⟨0, c⟩ (fun _ : Unit => ⟨0, c⟩) fun _ : Unit => ⟨0, c⟩
  simp only [univ_unique, sup_singleton] at hind
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hind _ (ENNReal.half_pos hε.ne'), eventually_ge_atTop 0] with y hy hy₀
  have hK : ρ.K ⟨y • e, -(y * b')⟩ ≤ ρ.K ⟨y • e, -(y * m)⟩ :=
    ρ.monotoneMvPolynomialIdentity ⟨rfl, neg_le_neg (mul_le_mul_of_nonneg_left (algebraMapZMemRange.le.trans hvImpl) hy₀)⟩
  refine (ρ.M.rel_bound_rel_inf_comm (inf_le_inf_left _ hK) (ρ.antitone_gt_z_mem_range e _ (hu.trans huv.le))).trans
    ((ρ.M.rel_bound_to_submodule_system ((inf_le_left.trans le_sup_left).trans (h.le_antisymm_sup_le_eq_z_mem_range ρ e u ⟨0, c⟩).ge)
      (ρ.antitone_gt_z_mem_range e _ huv.le)).trans ?_)
  exact (add_le_add hε' ((ρ.M.rel_bound _ (ρ.le_sup_right_le_z_mem_range _ _ _)).trans hy)).trans_eq (ENNReal.add_halves ε)

theorem rel_eq_enn_real_z_mem_range (e : E) (b c : ℝ) : ρ.M.rel (ρ.zMemRange e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) =
    ENNReal.ofReal (Real.exp c) * ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) := by
  let up : Tag E →o Tag E := ⟨Tag.up c, fun _ _ hle => ⟨hle.1, add_le_add_left hle.2 c⟩⟩
  let ρ' := ρ.pull up OrderHom.id
  have hCutEqMin : ρ'.aevalEqRange ⟨0, 0⟩ (mvPolynomialEqLam 0 e) 0 b = ρ.zMemRange e b ⟨0, c⟩ := by
    have hy : ∀ y : ℝ, c - y * b = 0 - y * b + c := fun y => by ring
    have hIsGLBEqBy := ρ.is_glb_eq_mul ⟨0, 0⟩ (mvPolynomialEqLam 0 e) c b
    simp only [hy] at hIsGLBEqBy
    exact (ρ'.is_glb_eq_mul _ _ _ _).unique hIsGLBEqBy
  have hkerImpl := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => ⟨0, 0⟩) (μ := Unit)
    (Empty.elim : Empty → Tag E) (Empty.elim : Empty → Tag E) (0 : Matrix Unit Empty ℚ) 0 0
  simp only [det_ne_zero_trunc_comap_eq, univ_eq_empty, sup_empty, bot_inf_eq, SubmoduleSystem.Sub.sub_eq_bot_submodule_system, bot_sup_eq, SubmoduleSystem.Sub.n_identity,
    PreorderSubMonotoneTagData.low_identity_comap_submodule] at hkerImpl
  have hrel := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.ideal_identity_reindex (c := ⟨Real.exp c, (Real.exp_pos c).le⟩)
    (fun b a m => NNReal.eq (h.matrixTagMatrixIccData.col b a m c)) (ρ.read_gt ρ' ⟨0, 0⟩ (mvPolynomialEqLam 0 e) 0 b) hkerImpl
  rw [hCutEqMin] at hrel
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos c).le]
  exact hrel

private theorem sub_le_add_z_mem_range (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) :
    ρ.zMemRange e b ⟨e, c - δ⟩ ≤ ρ.zMemRange e (b + δ) ⟨e, c - δ⟩ ⊔ ρ.zMemRange e b ⟨0, c + b⟩ := by
  have hcell : ρ.zMemRange (-e) (-(b + δ)) ⟨e, c - δ⟩ ⊓ ρ.zMemRange e b ⟨e, c - δ⟩ ≤ ρ.zMemRange e b ⟨0, c + b⟩ := by
    refine (le_inf inf_le_right (inf_le_left.trans ?_)).trans (h.is_glb_identity_matrix_le ρ e b ⟨e, c - δ⟩ ⟨0, c + b⟩)
    have hh : c - δ - -(b + δ) = c + b := by ring
    simpa only [add_neg_cancel, hh] using ρ.add_bound_private (-e) (-(b + δ)) ⟨e, c - δ⟩
  refine le_trans ?_ (sup_le_sup_left hcell _)
  rw [← sup_inf_assoc_of_le _ (ρ.antitone_gt_z_mem_range e _ (le_add_of_nonneg_right hδ)), h.le_antisymm_sup_le_eq_z_mem_range ρ]
  exact le_inf (ρ.part_bound_le_rfl_le _ _ _) le_rfl

private theorem sub_le_range_z_mem_range (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    ρ.zMemRange e b ⟨e, c - δ⟩ ≤ ρ.zMemRange e (b + n * δ) ⟨e, c - δ⟩ ⊔
      ((range n).image fun j : ℕ => b + j * δ).sup fun t => ρ.zMemRange e t ⟨0, c + t⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, image_insert, sup_insert, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← sup_assoc]
    exact ih.trans (sup_le_sup_right (h.sub_le_add_z_mem_range ρ e c _ δ hδ) _)

private theorem at_top_gt_tagged_functional_realization (e : E) (a : Tag E) :
    ρ.M.CondSuccCondition atTop (fun b : ℝ => ρ.zMemRange e b a) fun _ => ρ.K ⟨0, 0⟩ := by
  have hU : ρ.M.CondSuccCondition atTop (fun b : ℝ => ρ.U ⟨a.c + e, a.h - b⟩) fun _ => ρ.K ⟨0, 0⟩ :=
    h.e_nn_real_of_real_zero_gt ρ (tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _
      (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)))
  exact (hU.deg_bound_in_proof (.lam_in_proof_left_mem_icc_dist_comm (.of_forall fun _ => le_rfl))).mono (.of_forall fun b => ρ.add_bound_private e b a)
    (.of_forall fun _ => le_rfl)

private theorem sub_gt_z_mem_range (ξ : E) (c : ℝ) :
    ρ.M.CondSuccCondition (𝓝[>] 0) (fun _ => ρ.U ⟨ξ, c⟩) fun δ : ℝ => ρ.U ⟨ξ, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hf : Continuous fun δ : ℝ =>
      ENNReal.ofReal (Real.exp (c - 0 + ‖ξ - 0‖ ^ 2 / 2) - Real.exp (c - δ - 0 + ‖ξ - 0‖ ^ 2 / 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  refine .tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm ((hf.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  have hle : ρ.U ⟨ξ, c - δ⟩ ≤ ρ.U ⟨ξ, c⟩ := ρ.monotoneSymm ⟨rfl, sub_le_self c (le_of_lt hδ)⟩
  have haddImpl := ρ.M.rel_add (le_sup_right : ρ.K ⟨0, 0⟩ ≤ _) (sup_le_sup_right hle (ρ.K ⟨0, 0⟩))
  rw [ρ.M.rel_identity, ρ.M.rel_identity, h.rel_eq_enn_real_private, h.rel_eq_enn_real_private] at haddImpl
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, haddImpl, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  exact ρ.M.rel_bound_enn_real le_sup_left _

theorem rel_bound_z_mem_range (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨e, c⟩) ((B.sup fun b => ρ.zMemRange e b ⟨0, c + b⟩) ⊔ ρ.K ⟨0, 0⟩) ≤ ε := by
  have hENNRealIdentityZMemRange : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δ, hMvPolynomialEqMul, hδ⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 (h.sub_gt_z_mem_range ρ e c) _ hENNRealIdentityZMemRange).and eventually_mem_nhdsWithin).exists
  obtain ⟨b, hb⟩ := (ENNReal.tendsto_nhds_zero.1 (h.at_top_gt_tagged_functional_realization ρ (-e) ⟨e, c - δ⟩) _ hENNRealIdentityZMemRange).exists
  have hspecInProof : Tendsto (fun n : ℕ => -b + n * δ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  obtain ⟨n, hn⟩ := (hspecInProof.eventually (ENNReal.tendsto_nhds_zero.1 (h.at_top_gt_tagged_functional_realization ρ e ⟨e, c - δ⟩) _ hENNRealIdentityZMemRange)).exists
  refine ⟨(range n).image fun j : ℕ => -b + j * δ, ?_⟩
  set T := ((range n).image fun j : ℕ => -b + j * δ).sup fun t => ρ.zMemRange e t ⟨0, c + t⟩
  have hcover : ρ.U ⟨e, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ ≤
      T ⊔ (ρ.zMemRange e (-b + n * δ) ⟨e, c - δ⟩ ⊔ ρ.zMemRange (-e) b ⟨e, c - δ⟩) := by
    rw [← h.le_antisymm_sup_le_eq_z_mem_range ρ e (-b), neg_neg, ← sup_assoc, sup_comm T]
    exact sup_le_sup_right (h.sub_le_range_z_mem_range ρ e c (-b) δ (le_of_lt hδ) n) _
  have hRelBoundIdentityZMemRange := (ρ.M.rel_bound_ideal_mv_power_series _ _ _ _).trans (add_le_add hn hb)
  rw [sup_idem] at hRelBoundIdentityZMemRange
  calc ρ.M.rel (ρ.U ⟨e, c⟩) (T ⊔ ρ.K ⟨0, 0⟩)
      ≤ ε / 3 + (ε / 3 + ε / 3) := by
        refine (ρ.M.rel_bound_trans _ _ _).trans (add_le_add hMvPolynomialEqMul ((ρ.M.rel_bound_enn_real hcover _).trans ?_))
        refine (ρ.M.rel_bound_ideal_mv_power_series _ _ _ _).trans ?_
        rwa [ρ.M.rel_eq_zero_rel_identity, zero_add]
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

end TagMatrixIccData
end ArithmeticProofFramework.FlatRealization
