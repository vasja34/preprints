-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeRank
import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.Drop

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ZeroNeTopSupMemTheory
namespace ClosedSubmoduleSystem
variable (T : ClosedSubmoduleSystem) {ι κ : Type} [Fintype ι] [Fintype κ]

def limUnderAtTopBoundedDegree (S : T.toSubmoduleSystem.Sub ι) (n : T.toSubmoduleSystem.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S

def BoundedDegreeImpl (n : T.toSubmoduleSystem.Sub Unit) (φ : ℝ) : Prop := T.scale φ T.o ≤ n ∧ n ≤ T.scale (-φ) T.o

variable {T} {S S' : T.toSubmoduleSystem.Sub ι} {n n' : T.toSubmoduleSystem.Sub Unit}

theorem monotone_gt_comap_distinct (hS : T.IsPure S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S := fun _ _ h =>
  comap_distinct_bound_comap_at_zero (inf_le_inf_left _ (sub_add_cancel_sub_nonneg_le (neg_le_neg h) hS.1)) (rel_distinct_unit hS hn _)
    (rel_distinct_trans hS inf_le_right)

theorem tendsto_gt_comap_distinct (hS : T.IsPure S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S) atTop (𝓝 (T.limUnderAtTopBoundedDegree S n)) := by
  refine tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup (monotone_gt_comap_distinct hS hn)
    ⟨(T.rel (n.pow ι) (T.o.pow ι)).toReal, ?_⟩⟩
  rintro _ ⟨φ, rfl⟩
  exact (monotone_gt_comap_distinct hS hn (le_max_left φ 0)).trans (comap_distinct_le_rel hS hn (le_max_right φ 0))

private theorem tendsto_gt_rel_bounded_degree (hS : T.IsPure S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.localRank S - (T.rel (T.scale (-φ) S) (n.pow ι)).toReal) atTop (𝓝 (T.limUnderAtTopBoundedDegree S n)) :=
  (tendsto_gt_comap_distinct hS hn).congr (comap_distinct_eq_rel_filtration_heights hS hn)

theorem comap_distinct_eq_integral_identity_bounded_degree (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.scale (-φ) S ∈ T.L ι ∧ T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S =
      T.toLatticeSystem.logIndex (n.pow ι) - T.toLatticeSystem.logIndex (n.pow ι ⊔ T.scale (-φ) S) + φ * T.localRank S := by
  have hL : n.pow ι ⊔ T.scale (-φ) S ∈ T.L ι :=
    (rel_iff ((T.C ι).sup_mem (comap_linear_map (T.L_le_C _ hn)) (T.scale_mem_C _ _ hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ (sub_univ_identity_mem hn)).2 (T.rel_bound _ le_sup_left))
  refine ⟨hL, ?_⟩
  rw [← comap_distinct_eq_integral_identity (sub_univ_identity_mem hn) hL, comap_distinct_eq_rel_comap_at_zero le_sup_left, T.rel_sup_left, comap_distinct_eq_rel_filtration_heights hS hn]
  ring

theorem comap_distinct_identity (hS : T.IsPure S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.scale (-φ) T.o) :
    T.limUnderAtTopBoundedDegree S n = T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S :=
  tendsto_nhds_unique (tendsto_gt_comap_distinct hS hn) <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop φ).mono fun _ hψ => by simp only [ioc_identity hS h hψ]

theorem comap_distinct_bound (hS : T.IsPure S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.toSubmoduleSystem.Sub ι} (h₁ : X ≤ n.pow ι)
    (h₂ : X ≤ T.scale (-φ) S) (hX : T.rel S X ≠ ∞) : T.comapDistinct X S ≤ T.limUnderAtTopBoundedDegree S n :=
  (comap_distinct_bound_comap_at_zero (le_inf h₁ h₂) hX (rel_distinct_trans hS inf_le_right)).trans
    ((monotone_gt_comap_distinct hS hn).ge_of_tendsto (tendsto_gt_comap_distinct hS hn) φ)

theorem value_eq_zero_bounded_degree (hS : T.IsPure S) : T.limUnderAtTopBoundedDegree S T.o = 0 := by
  rw [comap_distinct_identity hS submodule_system_sub_mem_comap_at_zero (φ := 0) (by rw [neg_zero, s_identity (T.L_le_C _ submodule_system_sub_mem_comap_at_zero)]), neg_zero, s_identity hS.1,
    inf_eq_right.2 hS.2.1, comap_distinct_eq_zero]

theorem sub_eq_zero_bounded_degree (hn : n ∈ T.L Unit) : T.limUnderAtTopBoundedDegree (⊥ : T.toSubmoduleSystem.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendsto_gt_comap_distinct sub_eq_zero_direct_sum_submodules.1 hn) <| by
    simpa only [sub_eq_bot_range_gt_rel, inf_bot_eq, comap_distinct_eq_zero] using tendsto_const_nhds

theorem card_identity_bounded_degree (hn : n ∈ T.L Unit) : T.limUnderAtTopBoundedDegree (T.o.pow ι) n = Fintype.card ι * T.toLatticeSystem.logIndex n := by
  have hN : n.pow ι ∈ T.L ι := sub_univ_identity_mem hn
  have hvol : T.toLatticeSystem.logIndex (n.pow ι) = Fintype.card ι * T.toLatticeSystem.logIndex n := by
    simp only [LatticeSystem.logIndex, T.rel_eq_card, ENNReal.toReal_mul, ENNReal.toReal_natCast, SubmoduleSystem.Sub.n_identity]
    ring
  have htail : Tendsto (fun φ : ℝ => T.rel (n.pow ι) (T.scale (-φ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN) (fun _ => zero_le)
      fun _ => le_self_add
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail).const_sub (T.toLatticeSystem.logIndex (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero] at hlim
  refine tendsto_nhds_unique (tendsto_gt_comap_distinct is_pure_pow_and_rank.1 hn) (hvol ▸ hlim.congr fun φ => ?_)
  have hCutEqMin : n.pow ι ⊓ T.scale (-φ) (T.o.pow ι) ∈ T.L ι := (T.L ι).inf_mem hN (h_s_tendsto_mem _ (T.pow_mem ι))
  rw [comap_distinct_eq_integral_identity hCutEqMin (T.pow_mem ι), LatticeSystem.integral_identity_eq_zero, Function.comp, ← T.rel_inf, ← comap_distinct_eq_rel inf_le_left,
    comap_distinct_eq_integral_identity hN hCutEqMin]
  ring

theorem add_identity_bounded_degree (hS : T.IsPure S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.limUnderAtTopBoundedDegree S (T.scale (-ϑ) n) = T.limUnderAtTopBoundedDegree S n + ϑ * T.localRank S := by
  have h := ((tendsto_gt_rel_bounded_degree hS hn).comp (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.localRank S)
  refine tendsto_nhds_unique (tendsto_gt_rel_bounded_degree hS (h_s_tendsto_mem _ hn)) (h.congr fun φ => ?_)
  rw [← univ_identity_sup_identity_eq _ (T.L_le_C _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring, single_eq_mul _ _ hS.1,
    rel_eq_enn_real _ (T.scale_mem_C _ _ hS.1) (comap_linear_map (T.L_le_C _ hn))]
  simp only [Function.comp, id]
  ring

theorem direct_sum_submodules_eq_add_bounded_degree {S' : T.toSubmoduleSystem.Sub κ} (hS : T.IsPure S) (hS' : T.IsPure S') (hn : n ∈ T.L Unit) :
    T.limUnderAtTopBoundedDegree (S.directSum S') n = T.limUnderAtTopBoundedDegree S n + T.limUnderAtTopBoundedDegree S' n := by
  refine tendsto_nhds_unique (tendsto_gt_rel_bounded_degree (hS.specialize_direct_sum hS').1 hn)
    (((tendsto_gt_rel_bounded_degree hS hn).add (tendsto_gt_rel_bounded_degree hS' hn)).congr fun φ => ?_)
  rw [(hS.specialize_direct_sum hS').2, direct_sum_submodules_identity_range_gt_rel _ hS.1 hS'.1, SubmoduleSystem.Sub.direct_sum_submodules_identity_rel_bound, T.rel_identity_filtration_heights,
    ENNReal.toReal_add (rel_distinct_filtration_heights hS hn _) (rel_distinct_filtration_heights hS' hn _)]
  ring

theorem sub_le_card_bounded_degree (hS : T.IsPure S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.limUnderAtTopBoundedDegree S n - T.limUnderAtTopBoundedDegree S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendsto_gt_rel_bounded_degree hS hn).sub (tendsto_gt_rel_bounded_degree hS hn')) fun φ => ?_
  have h := ENNReal.toReal_le_add' (T.rel_bound_trans (T.scale (-φ) S) (n.pow ι) (n'.pow ι))
    (fun e => absurd e (rel_distinct_filtration_heights hS hn _))
    (fun e => absurd e (rel_distinct (comap_linear_map (T.L_le_C _ hn)) (sub_univ_identity_mem hn')))
  rw [T.rel_eq_card, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem sub_le_mul_bounded_degree (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.BoundedDegreeImpl n φ) : |T.limUnderAtTopBoundedDegree S' n - T.limUnderAtTopBoundedDegree S n| ≤ φ * (T.localRank S' - T.localRank S) := by
  have hφ := value_nonneg_comap_at_zero (hb.1.trans hb.2)
  have h₁ : (T.rel (T.scale (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.scale (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (rel_distinct_filtration_heights hS' hn _) (T.rel_bound_enn_real ((monotone_in_proof _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (rel_le_enn_real_comap_at_zero hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (rel_distinct_filtration_heights hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (h_s_le hS' h)))] at h₂
  rw [comap_distinct_identity hS hn hb.2, comap_distinct_identity hS' hn hb.2, comap_distinct_eq_rel_filtration_heights hS hn, comap_distinct_eq_rel_filtration_heights hS' hn, abs_le]
  constructor <;> linarith

theorem rel_le_s {S'' : T.toSubmoduleSystem.Sub ι} (hS : T.IsPure S) (hS' : T.IsPure S') (hS'' : T.IsPure S'') (h : S ⊔ S' ≤ S'')
    (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limUnderAtTopBoundedDegree S n + T.limUnderAtTopBoundedDegree S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.limUnderAtTopBoundedDegree S'' n + T.limUnderAtTopBoundedDegree (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendsto_gt_rel_bounded_degree hS hn).add (tendsto_gt_rel_bounded_degree hS' hn)).sub_const _)
    ((tendsto_gt_rel_bounded_degree hS'' hn).add (tendsto_gt_rel_bounded_degree (hS.degree_of_le_n hS') hn)) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hsup : S ⊔ S' ∈ T.C ι := (T.C ι).sup_mem hS.1 hS'.1
  have hfin' := rel_distinct (T.scale_mem_C (-φ) _ hsup) (sub_univ_identity_mem (ι := ι) hn)
  have h₁ := T.rel_bound_trans (T.scale (-φ) S'') (T.scale (-φ) (S ⊔ S')) (n.pow ι)
  rw [rel_eq_enn_real _ hS''.1 hsup] at h₁
  have h₂ := T.rel_bound_lattice_systems_and_degrees (T.scale (-φ) S) (T.scale (-φ) S') (n.pow ι)
  rw [← sup_mem_hs_eq _ hS.1 hS'.1, ← inf_mem_hs_eq _ hS.1 hS'.1] at h₂
  have h₃ := ENNReal.toReal_le_add h₂ (rel_distinct_filtration_heights hS hn _) (rel_distinct_filtration_heights hS' hn _)
  rw [ENNReal.toReal_add hfin' (rel_distinct_filtration_heights (hS.degree_of_le_n hS') hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (add_le_s hS hS' hS'' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin hfin'
  simp only
  linarith

theorem submodule_system_bound_bounded_degree (t : Matrix κ ι ℤ) {S' : T.toSubmoduleSystem.Sub κ} (hS : T.IsPure S) (hK : T.IsPure (S ⊓ SubmoduleSystem.Sub.comap t ⊥))
    (hS' : T.IsPure S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limUnderAtTopBoundedDegree S n ≤ T.limUnderAtTopBoundedDegree (S ⊓ SubmoduleSystem.Sub.comap t ⊥) n + T.limUnderAtTopBoundedDegree S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendsto_gt_rel_bounded_degree hS hn)
    (((tendsto_gt_rel_bounded_degree hK hn).add (tendsto_gt_rel_bounded_degree hS' hn)).add_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hmapImpl : S.map t ∈ T.C κ := T.map_mem_C t S hS.1
  have hfin' := rel_distinct (T.scale_mem_C (-φ) _ hmapImpl) (sub_univ_identity_mem (ι := κ) hn)
  have h₁ := T.rel_bound_trans (T.scale (-φ) S') (T.scale (-φ) (S.map t)) (n.pow κ)
  rw [rel_eq_enn_real _ hS'.1 hmapImpl] at h₁
  have h₂ := T.rel_bound_matrix t (T.scale (-φ) S) (SubmoduleSystem.Sub.arithmetic_action_sum_mem_le t n)
  rw [← map_matrix_eq_units _ _ hS.1, ← sub_eq_bot_range_gt_rel (-φ), ← comap_submodule_identity_range_gt_rel _ _ hS.1 (T.bot_mem' κ)] at h₂
  have h₃ := ENNReal.toReal_mono (rel_distinct_filtration_heights hS hn _) h₂
  rw [ENNReal.toReal_add hfin' (rel_distinct_filtration_heights hK hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (comap_submodule_bound_comap_at_zero t hS hK hS' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin hfin'
  simp only
  linarith

theorem lim_under_eq_inf_comm_eq [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : T.IsPure S)
    (hn : n ∈ T.L Unit) : T.limUnderAtTopBoundedDegree (S.map t) n = T.limUnderAtTopBoundedDegree S n := by
  refine ((tendsto_gt_comap_distinct hS hn).congr fun φ => ?_).limUnder_eq
  rw [map_matrix_eq_units _ _ hS.1, inf_comm (n.pow κ), ← SubmoduleSystem.Sub.map_inf_comap, SubmoduleSystem.Sub.comap_submodule_identity_rel_bound h, comapDistinct, comapDistinct,
    T.rel_identity_sub_bound h, T.rel_identity_sub_bound h, inf_comm]

theorem tendsto_identity_bounded_degree (x : T.toLatticeSystem.X) : ∃ tr : ℕ → T.toLatticeSystem.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.scale (-(φ : ℝ)) T.o ⊔ T.scale φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨trunc x, trunc_identity_drop x, tendsto_trunc x, tendsto_gt_rel_drop x⟩

theorem mv_polynomial_identity_cmp_pure (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.BoundedDegreeImpl n φ) : ∃ x : T.toLatticeSystem.X, x.pt.1 = n :=
  ⟨valuationIdentityDrop hn hb.1 hb.2, rfl⟩

theorem rel_le_dist_bounded_degree (x x' : T.toLatticeSystem.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := ZeroNeTopSupMemTheory.rel_le_dist_bounded_degree x x'

theorem dist_le_rel (x x' : T.toLatticeSystem.X) {φ : ℝ} (h : T.BoundedDegreeImpl x.pt.1 φ) (h' : T.BoundedDegreeImpl x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  one_point_le_card x x' h.1 h.2 h'.1 h'.2

end ClosedSubmoduleSystem
end ArithmeticProofFramework
