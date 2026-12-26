-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubOrderIso

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.MapRelIffMapInfTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub
variable {R : Type} [CommRing R]

theorem rel_gt_finite_mass_submodule_system_lax_hom (M : MeasuredSubmoduleSystem.{u} R) (c : ℝ≥0) : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem M.toSubmoduleSystem fun A B => c * M.rel A B where
  rel_eq_zero h := by rw [M.rel_eq_zero_of_le h, mul_zero]
  hRelIdentity A B := by rw [M.rel_inf]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem e_nn_real_mul_i_sup_ne_sub_submodule_system {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞} (h : (⨆ n, c * f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])

private theorem tendsto_gt_at_top_sub_submodule_system (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c * f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))

theorem rel_gt_finite_mass_systems (M : FiniteMassSubmoduleSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    StrictSubRelRelMapDataMeasuredSubmoduleSystem (MeasuredSubmoduleSystem.subringLinearMap M.toSubmoduleSystem (fun A B => c * M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (e_nn_real_mul_i_sup_ne_sub_submodule_system hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_gt_at_top_sub_submodule_system c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (e_nn_real_mul_i_sup_ne_sub_submodule_system hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_gt_at_top_sub_submodule_system c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section Matrix2g
variable {κ : Type} [Fintype κ]

theorem submodule_system_gt_rel_finite_mass_systems (M : MeasuredSubmoduleSystem.{u} R) (A B : M.toSubmoduleSystem.Sub κ) (hBA : B ≤ A) :
    SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem (SubmoduleSystem.sNeMass A B hBA) fun S T => M.rel (subProductSubmodules S) (subProductSubmodules T) where
  rel_eq_zero h := M.rel_eq_zero_of_le (iff_submodule_iff_sub.2 h)
  hRelIdentity S T := by rw [subtype_submodule_identity_eq_product_submodules, M.rel_inf]
  rel_add h h' := M.rel_add (iff_submodule_iff_sub.2 h) (iff_submodule_iff_sub.2 h')
  rel_map t S T := by
    rw [subtype_submodule_identity_eq_measured_systems, matrix_identity_product_submodules, comap_submodule_identity_product_submodules, sup_assoc, sup_eq_right.2 (sub_identity_bot_le_le T), M.rel_map]
    refine M.rel_identity_anti ?_
    rw [inf_comm (Sub.comap _ _), ← inf_assoc, inf_eq_left.2 (le_top_sub_identity_le S)]

theorem submodule_system_gt_rel_measured_submodule_system (M : CompleteMeasuredSubmoduleSystem.{u} R) (A B : M.toSubmoduleSystem.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    StrictSubRelRelMapDataMeasuredSubmoduleSystem (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.sNeMass A B hBA) (fun S T => M.rel (subProductSubmodules S) (subProductSubmodules T)) h') where
  strict e := iff_submodule_iff_sub.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => subProductSubmodules (S n)) (fun _ _ l => iff_submodule_iff_sub.2 (hS l)) hb
        have low : B.mvPolynomialIffEval _ ≤ X := (sub_identity_bot_le_le (S 0)).trans (M.strict (h₀ 0))
        have high : X ≤ A.mvPolynomialIffEval _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_bound X (le_top_sub_identity_le (S n))
        refine ⟨subSNeMass hBA X, ?_⟩
        change (∀ n, M.rel _ (subProductSubmodules _) = 0) ∧ Tendsto (fun n => M.rel (subProductSubmodules _) _) _ _
        rw [x_identity_product_submodules low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => subProductSubmodules (S n)) (fun _ _ l => iff_submodule_iff_sub.2 (hS l)) hb
        have high : X ≤ A.mvPolynomialIffEval _ := (M.strict (h₀ 0)).trans (le_top_sub_identity_le (S 0))
        have low : B.mvPolynomialIffEval _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_bound_enn_real (sub_identity_bot_le_le (S n)) X
        refine ⟨subSNeMass hBA X, ?_⟩
        change (∀ n, M.rel (subProductSubmodules _) _ = 0) ∧ Tendsto (fun n => M.rel _ (subProductSubmodules _)) _ _
        rw [x_identity_product_submodules low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (subProductSubmodules _) (subProductSubmodules _) ≠ ∞
    rw [sub_identity_product_submodules, sub_identity_measured_systems, M.rel_eq_card_rel_identity]
    simpa using h
end Matrix2g

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → SubmoduleSystem.{u} R}
def productOrderIso (N : J → SubmoduleSystem.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (SubmoduleSystem.productSubmodules N).Sub ι where
  toFun := productSubmodulesSub
  invFun := productComponent
  left_inv := s_identity_product_submodules
  right_inv := product_submodules_components
  map_rel_iff' := iff_sub_iff_sub
theorem monotone_submodule_system_le {A B : (SubmoduleSystem.productSubmodules N).Sub ι} (h : A ≤ B) (j : J) : productComponent A j ≤ productComponent B j :=
  (productOrderIso N ι).symm.monotone h j
theorem map_inf_submodule_system_eq (A B : (SubmoduleSystem.productSubmodules N).Sub ι) (j : J) : productComponent (A ⊓ B) j = productComponent A j ⊓ productComponent B j :=
  congrFun ((productOrderIso N ι).symm.map_inf A B) j
theorem map_sup_matrix_eq (A B : (SubmoduleSystem.productSubmodules N).Sub ι) (j : J) : productComponent (A ⊔ B) j = productComponent A j ⊔ productComponent B j :=
  congrFun ((productOrderIso N ι).symm.map_sup A B) j
theorem conv_lhs_matrix_eq (t : Matrix κ ι R) (A : (SubmoduleSystem.productSubmodules N).Sub ι) (j : J) : productComponent (A.map t) j = (productComponent A j).map t := by
  conv_lhs => rw [← product_submodules_components A, ← sub_theore_gt, s_identity_product_submodules]
theorem comap_submodule_identity_sub_submodule_system (t : Matrix κ ι R) (A : (SubmoduleSystem.productSubmodules N).Sub κ) (j : J) :
    productComponent (A.comap t) j = (productComponent A j).comap t := by
  conv_lhs => rw [← product_submodules_components A, ← comap_submodule_identity_measured_systems, s_identity_product_submodules]
end Comp

variable [Fintype J]
theorem submodule_system_gt_rel (M : J → FiniteMassSubmoduleSystem.{u} R) : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    fun A B => ∑ j, (M j).rel (productComponent A j) (productComponent B j) where
  rel_eq_zero h := Finset.sum_eq_zero fun j _ => (M j).rel_eq_zero_of_le (monotone_submodule_system_le h j)
  hRelIdentity A B := by simp only [map_inf_submodule_system_eq, MeasuredSubmoduleSystem.rel_inf]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (monotone_submodule_system_le h j) (monotone_submodule_system_le h' j)
  rel_map t A B := by simp only [map_sup_matrix_eq, conv_lhs_matrix_eq, comap_submodule_identity_sub_submodule_system, MeasuredSubmoduleSystem.rel_map]

private theorem ne_top_of_le_ne_top_i_sup_mono_ne {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) : (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem tendsto_gt_at_top_finite_mass_systems {f : ℕ → J → ℝ≥0∞} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j

theorem submodule_system_gt_rel_finite_mass_submodule_system_lax_hom (M : J → FiniteMassSubmoduleSystem.{u} R) (h) : StrictSubRelRelMapDataMeasuredSubmoduleSystem (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    (fun A B => ∑ j, (M j).rel (productComponent A j) (productComponent B j)) h) where
  strict {_ _ A B} e := (productOrderIso _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => productComponent (A n) j)
          (fun _ _ l => monotone_submodule_system_le (hA l) j) (ne_top_of_le_ne_top_i_sup_mono_ne hb j)
        refine ⟨productSubmodulesSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [s_identity_product_submodules, h₀]
        · exact tendsto_gt_at_top_finite_mass_systems fun j => by simpa only [s_identity_product_submodules] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => productComponent (A n) j)
          (fun _ _ l => monotone_submodule_system_le (hA l) j) (ne_top_of_le_ne_top_i_sup_mono_ne hb j)
        refine ⟨productSubmodulesSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [s_identity_product_submodules, h₀]
        · exact tendsto_gt_at_top_finite_mass_systems fun j => by simpa only [s_identity_product_submodules] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => FiniteMassSubmoduleSystem.rel_distinct _ _

end Pi

end ArithmeticProofFramework.MapRelIffMapInfTheory
