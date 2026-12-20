-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeRank
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.ZeroNeTopSupMemTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toSubmoduleSystem.Sub ι} {n : T.toSubmoduleSystem.Sub Unit}

theorem comap_distinct_eq_zero (X : T.toSubmoduleSystem.Sub ι) : T.comapDistinct X X = 0 := sub_self _

theorem comap_distinct_eq_rel_comap_at_zero (h : X ≤ Y) : T.comapDistinct X Y = -(T.rel Y X).toReal := by
  rw [comapDistinct, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, zero_sub]

theorem comap_distinct_eq_rel (h : Y ≤ X) : T.comapDistinct X Y = (T.rel X Y).toReal := by
  rw [comapDistinct, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]

theorem comap_distinct_bound_comap_at_zero (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.comapDistinct X S ≤ T.comapDistinct Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.rel_bound_enn_real h S)) (ENNReal.toReal_mono hX (T.rel_bound S h))

theorem rel_distinct_comap_at_zero {Z : T.toSubmoduleSystem.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_bound_trans X Y Z)

theorem rel_distinct (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
  rel_distinct_comap_at_zero (rel_distinct_range_gt_rel hX) (T.fin Y hY).2

theorem submodule_system_sub_mem_comap_at_zero : T.o ∈ T.L Unit := SubmoduleSystem.Sub.n_identity T.o ▸ T.pow_mem Unit

theorem value_nonneg_direct_sum_submodules (S : T.toSubmoduleSystem.Sub ι) : 0 ≤ T.localRank S := ENNReal.toReal_nonneg

theorem h_s_le (hS' : T.IsPure S') (h : S ≤ S') : T.localRank S ≤ T.localRank S' :=
  ENNReal.toReal_mono (rel_distinct hS'.1 (h_s_tendsto_mem 1 (T.pow_mem ι))) (T.rel_bound_enn_real h _)

theorem inr_bound_eq_s (hS : T.IsPure S) : T.pureHull S = S :=
  le_antisymm (pure_hull_le hS.1 hS le_rfl) (inr_bound_bound hS.1 hS.2.1).2.1

theorem pure_sub_nonneg_eq (hS : T.IsPure S) {r s : ℝ} (h : r ≤ s) : T.scale r S ⊓ T.scale s (T.o.pow ι) = T.scale s S := by
  have e : s = r + (s - r) := by ring
  rw [e, single_eq_mul _ _ hS.1, single_eq_mul _ _ h_ss_identity_mem, ← inf_mem_hs_eq r hS.1 (T.scale_mem_C _ _ h_ss_identity_mem), hS.2.2 _ (sub_nonneg.2 h)]

theorem rel_eq_enn_real_comap_at_zero_filtration_heights (hS : T.IsPure S) (r s : ℝ) :
    T.rel (T.scale r S) (T.scale s S) = ENNReal.ofReal ((s - r) * T.localRank S) := by
  rcases le_total r s with h | h
  · have e : s = r + (s - r) := by ring
    rw [← hS.rel_eq_enn_real (sub_nonneg.2 h), ← rel_eq_enn_real r hS.1 (T.scale_mem_C _ _ hS.1), ← single_eq_mul _ _ hS.1, ← e]
  · rw [T.rel_eq_zero_of_le (sub_add_cancel_sub_nonneg_le h hS.1), ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (value_nonneg_direct_sum_submodules S))]

theorem rel_eq_enn_real_comap_at_zero (hS : T.IsPure S) (r : ℝ) : T.rel (T.scale r S) S = ENNReal.ofReal (-r * T.localRank S) := by
  simpa only [s_identity hS.1, zero_sub] using rel_eq_enn_real_comap_at_zero_filtration_heights hS r 0

theorem rel_eq_enn_real_is_pure (hS : T.IsPure S) (r : ℝ) : T.rel S (T.scale r S) = ENNReal.ofReal (r * T.localRank S) := by
  simpa only [s_identity hS.1, sub_zero] using rel_eq_enn_real_comap_at_zero_filtration_heights hS 0 r

theorem comap_distinct_eq_mul (hS : T.IsPure S) (φ : ℝ) : T.comapDistinct (T.scale (-φ) S) S = φ * T.localRank S := by
  rw [comapDistinct, rel_eq_enn_real_comap_at_zero, rel_eq_enn_real_is_pure, neg_neg, neg_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  · exact max_zero_sub_max_neg_zero_eq_self _
  all_goals exact hS

theorem add_le_s {S'' : T.toSubmoduleSystem.Sub ι} (hS : T.IsPure S) (hS' : T.IsPure S') (hS'' : T.IsPure S'') (h : S ⊔ S' ≤ S'') :
    T.localRank S + T.localRank S' ≤ T.localRank S'' + T.localRank (S ⊓ S') := by
  have e := inr_bound_identity_step_rank_integrals hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [inr_bound_eq_s hS, inr_bound_eq_s hS', inr_bound_eq_s (hS.degree_of_le_n hS')] at e
  linarith [h_s_le hS'' (pure_hull_le ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem comap_submodule_bound_comap_at_zero (t : Matrix κ ι ℤ) {B : T.toSubmoduleSystem.Sub κ} (hS : T.IsPure S) (hK : T.IsPure (S ⊓ Sub.comap t ⊥))
    (hB : T.IsPure B) (h : S.map t ≤ B) : T.localRank S ≤ T.localRank (S ⊓ Sub.comap t ⊥) + T.localRank B := by
  have e := inr_bound_identity_direct_sum_submodules t hS.1 hS.2.1
  rw [inr_bound_eq_s hS, inr_bound_eq_s hK] at e
  linarith [h_s_le hB (pure_hull_le (T.map_mem_C t S hS.1) hB h)]

theorem rel_distinct_filtration_heights (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.scale φ S) (n.pow ι) ≠ ∞ :=
  rel_distinct (T.scale_mem_C φ S hS.1) (sub_univ_identity_mem hn)

theorem rel_distinct_is_pure (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.scale φ S) (n.pow ι ⊓ T.scale φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_inf]
  exact rel_distinct_filtration_heights hS hn φ

theorem rel_distinct_trans (hS : T.IsPure S) {φ : ℝ} (h : X ≤ T.scale φ S) : T.rel X S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_bound_enn_real h S).trans (rel_eq_enn_real_comap_at_zero hS φ).le)

theorem rel_distinct_unit (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel S (n.pow ι ⊓ T.scale φ S) ≠ ∞ :=
  rel_distinct_comap_at_zero ((rel_eq_enn_real_is_pure hS φ).trans_ne ENNReal.ofReal_ne_top) (rel_distinct_is_pure hS hn φ)

theorem comap_distinct_eq_rel_filtration_heights (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S =
    φ * T.localRank S - (T.rel (T.scale (-φ) S) (n.pow ι)).toReal := by
  rw [comap_distinct_identity_range_gt_rel (S' := T.scale (-φ) S) ((T.rel_eq_zero_of_le inf_le_right).trans_ne ENNReal.zero_ne_top)
    (rel_distinct_is_pure hS hn _) (rel_distinct_trans hS le_rfl)
    ((rel_eq_enn_real_is_pure hS _).trans_ne ENNReal.ofReal_ne_top), comap_distinct_eq_mul hS, comap_distinct_eq_rel_comap_at_zero inf_le_right, inf_comm, T.rel_inf]
  ring

theorem comap_distinct_le_rel (hS : T.IsPure S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (sub_univ_identity_mem hn)).1 ?_)
  have e := pure_sub_nonneg_eq hS (neg_nonpos.2 h)
  rw [s_identity h_ss_identity_mem, s_identity hS.1] at e
  calc T.rel (n.pow ι ⊓ T.scale (-φ) S) S ≤ T.rel (n.pow ι ⊓ T.scale (-φ) S) (n.pow ι ⊓ T.scale (-φ) S ⊓ T.o.pow ι) :=
        T.rel_bound _ ((inf_le_inf_right _ inf_le_right).trans e.le)
    _ ≤ T.rel (n.pow ι) (T.o.pow ι) := (T.rel_inf _ _).trans_le (T.rel_bound_enn_real inf_le_left _)

theorem ioc_identity (hS : T.IsPure S) {φ ψ : ℝ} (h : n ≤ T.scale (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.scale (-ψ) S = n.pow ι ⊓ T.scale (-φ) S := by
  have hn : n.pow ι ≤ T.scale (-φ) (T.o.pow ι) := by
    rw [univ_identity_sup_identity_eq _ (T.L_le_C _ submodule_system_sub_mem_comap_at_zero)]
    exact rel_le h
  rw [← pure_sub_nonneg_eq hS (neg_le_neg hψ), ← inf_assoc, inf_right_comm, inf_eq_left.2 hn]

theorem value_nonneg_comap_at_zero {φ : ℝ} (h : T.scale φ T.o ≤ T.scale (-φ) T.o) : 0 ≤ φ := by
  have := (T.toLatticeSystem.strict_mono_gt_integral_identity Unit).monotone
    (show (⟨_, h_s_tendsto_mem φ submodule_system_sub_mem_comap_at_zero⟩ : T.L Unit) ≤ ⟨_, h_s_tendsto_mem (-φ) submodule_system_sub_mem_comap_at_zero⟩ from h)
  simp only [integral_identity_identity_range_gt_rel _ submodule_system_sub_mem_comap_at_zero, Fintype.card_unit, Nat.cast_one] at this
  linarith

theorem rel_le_enn_real_comap_at_zero (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.scale φ T.o ≤ n) : T.rel (T.scale (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.localRank S' - T.localRank S)) + T.rel (T.scale (-φ) S) (n.pow ι) := by
  have ho : T.scale φ (T.o.pow ι) ≤ n.pow ι := by
    rw [univ_identity_sup_identity_eq _ (T.L_le_C _ submodule_system_sub_mem_comap_at_zero)]
    exact rel_le hn
  refine (T.rel_bound_trans _ (T.scale (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.rel_identity _ _).le)
  have hw := hS'.rel_le_enn_real_direct_sum_submodules hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, subInProof, ← rel_eq_enn_real (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.scale_mem_C _ _ h_ss_identity_mem)),
    sup_mem_hs_eq _ hS.1 (T.scale_mem_C _ _ h_ss_identity_mem), ← single_eq_mul _ _ h_ss_identity_mem, show -φ + 2 * φ = φ by ring] at hw
  exact (T.rel_bound _ (sup_le_sup_left ho _)).trans hw

end ArithmeticProofFramework.ZeroNeTopSupMemTheory
