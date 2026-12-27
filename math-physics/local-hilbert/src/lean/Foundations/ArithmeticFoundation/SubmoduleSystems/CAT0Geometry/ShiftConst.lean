-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.ValueEqZero

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

variable {x x' : L2Filtration L}

theorem s_eq_step (h : IsOpposite x x') (z : L2Filtration L) : PairingsCancelOnSteps x x' z ↔ conePairing z x + conePairing z x' = 0 := by
  have split : ∀ a, (conePairing (ofLatticeElement (z.step a)) x - if a ≤ 0 then x.firstMoment else 0) +
      (conePairing (ofLatticeElement (z.step a)) x' - if a ≤ 0 then x'.firstMoment else 0) =
      conePairing (ofLatticeElement (z.step a)) x + conePairing (ofLatticeElement (z.step a)) x' := fun a => by
    rw [neg_identity_integral_map_eq h]
    split_ifs <;> ring
  have int : Integrable fun a => conePairing (ofLatticeElement (z.step a)) x + conePairing (ofLatticeElement (z.step a)) x' :=
    ((integrable_gt_step_deg_identity_top_identity_gt z x).add (integrable_gt_step_deg_identity_top_identity_gt z x')).congr (.of_forall split)
  have matrixBoundIntegralLeReal : conePairing z x + conePairing z x' = ∫ a, (conePairing (ofLatticeElement (z.step a)) x + conePairing (ofLatticeElement (z.step a)) x') := by
    rw [integrable_eq_step z x, integrable_eq_step z x', ← integral_add (integrable_gt_step_deg_identity_top_identity_gt z x) (integrable_gt_step_deg_identity_top_identity_gt z x')]
    simp only [split]
  rw [matrixBoundIntegralLeReal]
  refine ⟨fun k => integral_eq_zero_of_ae (.of_forall k), fun e a => ?_⟩
  have ae := f_eq_volume int (integrable_zero ..) (.of_forall fun a => matrix_nonpos_prod_mk_left_hn h _) (by simp [e])
  exact le_antisymm_mono_eq ae ((tendsto_gt_step_of_lattice_element z x a).add (tendsto_gt_step_of_lattice_element z x' a))
    tendsto_const_nhds

private theorem integrable_eq_step_shift_const (x x' : L2Filtration L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    conePairing (ofLatticeElement S) x + conePairing (ofLatticeElement S) x' = ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have int := integrable_gt_step S x
  have is_integral_iff := (integrable_gt_step S x').comp_neg
  have ae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith)]
      ring
  refine ⟨(int.add is_integral_iff).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_add int is_integral_iff, step_identity_deg_identity_top_identity_gt, step_identity_deg_identity_top_identity_gt,
    integral_neg_eq_self fun a => val (S ⊓ x'.step a) - if a ≤ 0 then val S else 0]

private theorem step_identity_shift_const (h : IsOpposite x x') (S : L) {a : ℝ} (ha : x.rankMeasure {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  rw [← RealValuedLattice.val_sup_add_val_inf, ← inf_inf_distrib_left, (is_compl_step_value_eq_zero h ha).inf_eq_bot, inf_bot_eq, CompleteRankLattice.val_bot, add_zero]

theorem step_iff_shift_const (h : IsOpposite x x') (S : L) :
    PairingsCancelAt x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨int, eq⟩ := integrable_eq_step_shift_const x x' S
  refine ⟨fun k a => ?_, fun k => (matrix_nonpos_prod_mk_left_hn h _).antisymm (eq ▸ integral_nonneg fun a => sub_nonneg.2 (k a))⟩
  have le : ∀ᵐ b, val (S ⊓ x.step b) + val (S ⊓ x'.step (-b)) - val S ≤ (0 : ℝ → ℝ) b := by
    filter_upwards [value_eq_zero_cat0_geometry x] with b hb
    rw [← step_identity_shift_const h S hb]
    exact sub_nonpos.2 (strict_monotone_le (sup_le inf_le_left inf_le_left))
  have ae := f_eq_volume int (integrable_zero ..) le (by rw [← eq, k]; simp)
  refine u_le_v_deg_identity_top_identity_gt ?_ tendsto_const_nhds ((tendsto_gt_step_l2_filtration S x a).add_const _)
  filter_upwards [ae] with b hb hba
  have := strict_monotone_le (inf_le_inf_left S (x'.anti (neg_le_neg hba.le)))
  rw [Pi.zero_apply] at hb
  linarith

theorem s_eq_step_shift_is_compl (h : IsOpposite x x') (S : L) : PairingsCancelAt x x' S ↔
    ∀ a, x.rankMeasure {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun k a ha => ?_, fun k => (matrix_nonpos_prod_mk_left_hn h _).antisymm ?_⟩
  · refine (RealValuedLattice.a_eq_b_directed_partial_sups (sup_le inf_le_left inf_le_left) ?_).symm
    rw [step_identity_shift_const h S ha]
    exact (step_iff_shift_const h S).1 k a
  · rw [(integrable_eq_step_shift_const x x' S).2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [value_eq_zero_cat0_geometry x] with a ha
    rw [← step_identity_shift_const h S ha, ← k a ha, sub_self]
    rfl

theorem unfold_matrix_nonpos (h : IsOpposite x x') {S T : L} (hS : PairingsCancelAt x x' S) (hT : PairingsCancelAt x x' T) :
    PairingsCancelAt x x' (S ⊔ T) ∧ PairingsCancelAt x x' (S ⊓ T) := by
  have h₁ := matrix_bound_shift_is_compl x S T
  have h₂ := matrix_bound_shift_is_compl x' S T
  have h₃ := matrix_nonpos_prod_mk_left_hn h (ofLatticeElement (S ⊔ T))
  have h₄ := matrix_nonpos_prod_mk_left_hn h (ofLatticeElement (S ⊓ T))
  simp only [PairingsCancelAt] at *
  constructor <;> linarith

theorem sup_closed_inclusion (h : IsOpposite x x') : PairingsCancelAt x x' ⊥ ∧ PairingsCancelAt x x' ⊤ ∧
    SupClosed {S | PairingsCancelAt x x' S} ∧ InfClosed {S | PairingsCancelAt x x' S} ∧
    RealValuedLattice.rankClosure {S | PairingsCancelAt x x' S} ⊆ {S | PairingsCancelAt x x' S} := by
  refine ⟨by simp [PairingsCancelAt, of_lattice_element_bot], by simp [PairingsCancelAt, top_identity_deg_identity_top_identity_gt, neg_identity_integral_map_eq h],
    fun _ hS _ hT => (unfold_matrix_nonpos h hS hT).1, fun _ hS _ hT => (unfold_matrix_nonpos h hS hT).2, fun S hS => ?_⟩
  refine (is_closed_in_proof_prod_mk_left_hn x x').closure_subset (a := ofLatticeElement S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨T, hT, d⟩ := hS (ε ^ 2) (by positivity)
  exact ⟨ofLatticeElement T, hT, by rwa [dist_identity_max_bound, Real.sqrt_lt' hε]⟩

private theorem add_bound_shift_const (h : IsOpposite x x') {S A B : L} (hS : PairingsCancelAt x x' S) {t : ℝ} (hA : x.step t ≤ A)
    (hB : ∀ c < t, x'.step (-c) ≤ B) : val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  refine le_trans ?_ (add_le_add_left (strict_monotone_le (inf_le_inf_left S hA)) _)
  refine u_le_v_deg_identity_top_identity_gt (.of_forall fun c hc => ?_) tendsto_const_nhds
    ((tendsto_gt_step_l2_filtration S x t).add_const _)
  exact ((step_iff_shift_const h S).1 hS c).trans (add_le_add_right (strict_monotone_le (inf_le_inf_left S (hB c hc))) _)

theorem shift_const (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hφ' : PrimesPminLogPminData fun a => -φ (-a))
    {S : L} (hS : PairingsCancelAt x x' S) : PairingsCancelAt (L2Filtration.comp φ hφ x) (L2Filtration.comp _ hφ' x') S := by
  refine (step_iff_shift_const (measurable_mono h φ hφ hφ') S).2 fun a => ?_
  have up : ∀ b, a ≤ φ b → x.step b ≤ (L2Filtration.comp φ hφ x).step a := fun b hb =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb
  have down : ∀ c, φ c ≤ a → x'.step (-c) ≤ (L2Filtration.comp _ hφ' x').step (-a) := fun c hc =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | -a ≤ -φ (-b)}) => x'.step b) (-c) (by simpa using hc)
  by_cases all : ∀ b, a ≤ φ b
  · rw [top_le_iff.1 (x.top.ge.trans (iSup_le fun b => up b (all b))), inf_top_eq]
    exact le_add_of_nonneg_right (padic_val_rat_nonneg _)
  by_cases all' : ∀ c, φ c ≤ a
  · have top : ⊤ ≤ (L2Filtration.comp _ hφ' x').step (-a) :=
      x'.top.ge.trans (iSup_le fun b => by simpa using down (-b) (all' _))
    rw [top_le_iff.1 top, inf_top_eq]
    exact le_add_of_nonneg_left (padic_val_rat_nonneg _)
  push Not at all all'
  obtain ⟨c₀, hc₀⟩ := all
  obtain ⟨b₀, hb₀⟩ := all'
  have bdd : BddBelow {b | a ≤ φ b} := ⟨c₀, fun b hb => (hφ.mono.reflect_lt (hc₀.trans_le hb)).le⟩
  have below : ∀ c < sInf {b | a ≤ φ b}, φ c ≤ a := fun c hc =>
    (not_le.1 fun hac => hc.not_ge (csInf_le bdd hac)).le
  have above : ∀ b, sInf {b | a ≤ φ b} < b → a ≤ φ b := fun b hb => by
    obtain ⟨b', hb', lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀.le⟩ hb
    exact hb'.trans (hφ.mono lt.le)
  rcases le_total a (φ (sInf {b | a ≤ φ b})) with ht | ht
  · exact add_bound_shift_const h hS (up _ ht) fun c hc => down c (below c hc)
  · rw [add_comm]
    exact add_bound_shift_const ((box_mid_identity_eq _ _).trans h) ((add_comm _ _).trans hS) (down _ ht)
      fun c hc => up _ (above _ (lt_neg.1 hc))

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
