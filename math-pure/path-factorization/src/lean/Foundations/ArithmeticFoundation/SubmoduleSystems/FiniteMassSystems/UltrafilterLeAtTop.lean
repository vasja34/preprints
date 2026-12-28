-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.StepStrictBound
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubmoduleSystemSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open RadialMetricAction

theorem L2Filtration.IsOpposite.dist_identity_ultrafilter_le_at_top {L : Type*} [CompleteRankLattice L] {x x' : L2Filtration L} (h : L2Filtration.IsOpposite x x') (A : ℝ≥0) :
    dist x' (x'.truncate A) = dist x (x.truncate A) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [L2Filtration.dist_eq_max, L2Filtration.dist_eq_max, h.cast_gt_ne_sec, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  {x x' : ∀ i, L2Filtration (L i)}

theorem L2Filtration.FilterDistCondition.top_in_proof (hx : L2Filtration.FilterDistCondition 𝒰 x) (h : ∀ i, L2Filtration.IsOpposite (x i) (x' i)) : L2Filtration.FilterDistCondition 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A e => e.mono fun i hi => ((h i).dist_identity_ultrafilter_le_at_top A).trans_le hi

theorem L2Filtration.FilterDistCondition.root_filter_eventually_le_const (hx : L2Filtration.FilterDistCondition 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    L2Filtration.FilterDistCondition 𝒰 x' := .root_filter fun _ hε =>
  ⟨x, hx, (h.eventually_le_const hε).mono fun _ hi => (dist_comm _ _).trans_le hi⟩

namespace CompleteRankLattice.UltrafilterSubmoduleSystemProduct
variable (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N)
theorem dist_eq_zero_tendsto_nhds_unique_eq (hx : L2Filtration.FilterDistCondition 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    U.mvPolynomialIffHyperfilter x = U.mvPolynomialIffHyperfilter x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.tendsto_gt_dist hx (hx.root_filter_eventually_le_const h)) h)

theorem lim_identity_const_identity (hx : L2Filtration.FilterDistCondition 𝒰 x) (h : ∀ i, L2Filtration.IsOpposite (x i) (x' i)) : L2Filtration.IsOpposite (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter x') := by
  rw [L2Filtration.IsOpposite, ← (U.lim_identity hx (hx.top_in_proof h)).2, U.limsup_congr_mono_eq (y := fun _ => L2Filtration.const 0) (.of_forall h),
    (U.const_identity_mv_polynomial_iff_hyperfilter 0).2, L2Filtration.const_identity_top_comap_bound_const_data]

theorem cls_in_proof_ultrafilter_le_at_top (hx : L2Filtration.FilterDistCondition 𝒰 x) (hx' : L2Filtration.FilterDistCondition 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, L2Filtration.PairingsCancelAt (x i) (x' i) (S i)) : L2Filtration.PairingsCancelAt (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter x') (U.cls S) := by
  rw [L2Filtration.PairingsCancelAt, ← (U.cls_identity_mv_polynomial_iff_hyperfilter S).2]
  exact tendsto_nhds_unique ((U.tendsto_gt_lim (U.cls_identity_mv_polynomial_iff_hyperfilter S).1 hx).add (U.tendsto_gt_lim (U.cls_identity_mv_polynomial_iff_hyperfilter S).1 hx'))
    (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end CompleteRankLattice.UltrafilterSubmoduleSystemProduct
end Lattice

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem step_identity_apply_ite_eq_ultrafilter_le_at_top {M : FiniteMassSubmoduleSystem.{u} R} (x : M.F) (A : ℝ≥0) : (subFiniteMassSubmoduleSystemSub ι x).truncate A = subFiniteMassSubmoduleSystemSub ι (x.truncate A) := by
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [L2Filtration.step_identity, step_identity_finite_mass_submodule_system_sub, apply_ite (SubmoduleSystem.Sub.pow ι), SubmoduleSystem.Sub.sub_eq_top_left, SubmoduleSystem.Sub.sub_eq_bot_exacts]

theorem sub_identity_ultrafilter_le_at_top {M : FiniteMassSubmoduleSystem.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  refine le_antisymm (le_iInf fun j => SubmoduleSystem.Sub.span_bound_left (iInf_le U j)) ?_
  rw [SubmoduleSystem.Sub.pow_eq_enn_real]
  refine Finset.le_inf fun i _ => ?_
  rw [comap_i_inf_impl]
  exact iInf_mono fun j => by rw [SubmoduleSystem.Sub.pow_eq_enn_real]; exact Finset.inf_le (Finset.mem_univ i)

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteMassSubmoduleSystem.{u} R} {N : FiniteMassSubmoduleSystem.{u} R} {x : ∀ i, (P i).F}
theorem pos_card_gt (hx : L2Filtration.FilterDistCondition 𝒰 x) : L2Filtration.FilterDistCondition 𝒰 fun i => subFiniteMassSubmoduleSystemSub ι (x i) := fun ε hε => by
  have pos : 0 < √(Fintype.card ι : ℝ) + 1 := by positivity
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι : ℝ) + 1)) (by positivity)
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [step_identity_apply_ite_eq_ultrafilter_le_at_top]
  refine (L2Filtration.dist_bound_shift_is_compl _ _ _ _ _ _ _).trans ?_
  rw [le_div_iff₀ pos] at hi
  linarith [dist_nonneg (x := x i) (y := (x i).truncate A)]

theorem UltrafilterSubmoduleSystemProduct.sub_identity_pow_gt (U : UltrafilterSubmoduleSystemProduct 𝒰 P N) (hx : L2Filtration.FilterDistCondition 𝒰 x) :
    subFiniteMassSubmoduleSystemSub ι (U.mvPolynomialIffHyperfilter x) = (U.subAppUltrafilter ι).mvPolynomialIffHyperfilter fun i => subFiniteMassSubmoduleSystemSub ι (x i) := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [step_identity_finite_mass_submodule_system_sub, CompleteRankLattice.UltrafilterSubmoduleSystemProduct.step_eq_iio _ hx, CompleteRankLattice.UltrafilterSubmoduleSystemProduct.step_eq_iio _ (pos_card_gt hx)]
  simp only [sub_identity_ultrafilter_le_at_top, UltrafilterSubmoduleSystemProduct.cls_eq_ideal_inclusion, step_identity_finite_mass_submodule_system_sub, U.ideal_inclusion_identity_unit]
end Pow

theorem LaxHom.dist_bound_ultrafilter_le_at_top {M N : FiniteMassSubmoduleSystem.{u} R} {d : LaxHom M N} {V : M.F} {V' : N.F} (top_in_proof : L2Filtration.IsOpposite (d.mapFiltration V) V')
    (comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps (d.mapFiltration V) V' (d.mapFiltration x)) (low_identity : ∀ x, conePairing (d.mapFiltration x) (d.mapFiltration V) = conePairing x V) (x y : M.F)
    (t : ℝ≥0) : dist (d.mapFiltration x) (d.mapFiltration y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have box : ∀ z, d.mapFiltration (z ⊞₂ t • V) = d.mapFiltration z ⊞₂ t • d.mapFiltration V := fun z => by
    rw [d.continuous_continuous_eq, d.continuous_continuous_eq_lipschitz_with]
    rw [d.continuous_continuous_eq_lipschitz_with, matrix_identity_cat0_geometry, matrix_identity_cat0_geometry, low_identity]
  rw [← (top_in_proof.smul t).dist_bound (top_in_proof.smul_step_condition (comapBound x) t) (top_in_proof.smul_step_condition (comapBound y) t), ← box, ← box]
  simpa using d.lipschitz_with_in_proof_lipschitz_with.dist_le_mul _ _

theorem tendsto_ge_dist_ultrafilter_le_at_top {M : FiniteMassSubmoduleSystem.{u} R} (V x y : M.F) : Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y))
    atTop (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  simp only [box_mid_identity_eq _ x, box_mid_identity_eq _ y]
  exact tendsto_atTop_ciInf (antitone_ge_dist V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

section Limit
variable {M N : FiniteMassSubmoduleSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.SubAntiAntitoneCastSuccLeSuccData} (U : UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (C i).grImpl) N)
  {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (is_open_mem_target : Tendsto (fun i => dist ((C i).step_condition_steps_closed V) ((C i).univTopIdentity (v i))) 𝒰 (𝓝 0))
include is_open_mem_target

theorem pow_gt_ultrafilter_le_at_top : L2Filtration.FilterDistCondition 𝒰 fun i => (C i).univTopIdentity (v i) :=
  (UltrafilterSubmoduleSystemProduct.of_forall_gt (fun i => (C i).valueNonnegPolynomialLe) V).root_filter_eventually_le_const is_open_mem_target

theorem top_gt_ultrafilter_le_at_top : L2Filtration.FilterDistCondition 𝒰 fun i => (C i).univTopIdentity fun j => -v i j :=
  (pow_gt_ultrafilter_le_at_top is_open_mem_target).top_in_proof fun i => (C i).matrix_finite_range_gt (v i)

theorem UltrafilterSubmoduleSystemProduct.app_gt_gt_ultrafilter_le_at_top : (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V = U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity (v i) :=
  (U.app_gt _ V).trans ((U.subAppUltrafilter Unit).dist_eq_zero_tendsto_nhds_unique_eq (UltrafilterSubmoduleSystemProduct.of_forall_gt _ V) is_open_mem_target)

theorem UltrafilterSubmoduleSystemProduct.top_gt_cls_gt (S : M.Sub ι) : L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub ι ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V))
    (subFiniteMassSubmoduleSystemSub ι (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j)) ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).app ι S) := by
  rw [U.app_gt_gt_ultrafilter_le_at_top is_open_mem_target, U.sub_identity_pow_gt (pow_gt_ultrafilter_le_at_top is_open_mem_target), U.sub_identity_pow_gt (top_gt_ultrafilter_le_at_top is_open_mem_target)]
  exact (U.subAppUltrafilter ι).cls_in_proof_ultrafilter_le_at_top (pos_card_gt (pow_gt_ultrafilter_le_at_top is_open_mem_target)) (pos_card_gt (top_gt_ultrafilter_le_at_top is_open_mem_target))
    fun i => (C i).step_identity_le_total_gt_univ_top_identity (v i) S

theorem UltrafilterSubmoduleSystemProduct.lam_gt_top_gt (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    TopComapBoundLowIdentityCastSuccLe (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe) V (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j) := by
  have lamGt := UltrafilterSubmoduleSystemProduct.of_forall_gt (𝒰 := 𝒰) fun i => (C i).valueNonnegPolynomialLe
  have top_in_proof : L2Filtration.IsOpposite ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V) (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j) := by
    rw [U.app_gt_gt_ultrafilter_le_at_top is_open_mem_target]
    exact (U.subAppUltrafilter Unit).lim_identity_const_identity (pow_gt_ultrafilter_le_at_top is_open_mem_target) fun i => (C i).matrix_finite_range_gt (v i)
  have comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V) (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j)
      ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration x) := fun x a => by
    rw [U.app_gt_gt_ultrafilter_le_at_top is_open_mem_target]
    exact (U.subAppUltrafilter Unit).cls_in_proof_ultrafilter_le_at_top (pow_gt_ultrafilter_le_at_top is_open_mem_target) (top_gt_ultrafilter_le_at_top is_open_mem_target)
      fun i => (C i).step_identity_le_total_gt (v i) (x.step a)
  have low_identity : ∀ x, conePairing ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration x) ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V) = conePairing x V :=
    fun x => by
      rw [U.app_gt, U.app_gt]
      exact tendsto_nhds_unique ((U.subAppUltrafilter Unit).tendsto_gt_lim (lamGt x) (lamGt V))
        (tendsto_const_nhds.congr fun i => ((C i).matrix_identity_step_strict_bound (hC i) x).symm)
  refine ⟨top_in_proof, comapBound, low_identity, fun x y => ?_⟩
  convert tendsto_ge_dist_ultrafilter_le_at_top V x y using 2
  refine le_antisymm (le_ciInf (LaxHom.dist_bound_ultrafilter_le_at_top top_in_proof comapBound low_identity x y)) ?_
  rw [U.app_gt, U.app_gt]
  exact ge_of_tendsto' ((U.subAppUltrafilter Unit).tendsto_gt_dist (lamGt x) (lamGt y)) fun i => (C i).dist_ge (hC i) x y
end Limit

theorem ultrafilter_le_at_top_finite_mass_systems (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : ClosedAppSubAppData G M)
    (hV : ∀ g, a.linearMapIff g V = V) : ∃ (C : ℕ → M.SubAntiAntitoneCastSuccLeSuccData) (𝒰 : Ultrafilter ℕ) (N : FiniteMassSubmoduleSystem.{u} R)
      (U : UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (C i).grImpl) N) (V' : N.F) (b : ClosedAppSubAppData G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      TopComapBoundLowIdentityCastSuccLe (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe) V V' ∧ (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).SubAppConditionFiniteMassSubmoduleSystemLaxHom a b ∧
      (∀ g, b.linearMapIff g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub ι ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V)) (subFiniteMassSubmoduleSystemSub ι V')
        ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).app ι S) := by
  choose C v hC lt using fun i : ℕ => step_strict_bound V (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  have le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have is_open_mem_target : Tendsto (fun i => dist ((C i).step_condition_steps_closed V) ((C i).univTopIdentity (v i))) (hyperfilter ℕ) (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (lt i).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left le
  obtain ⟨N, ⟨U⟩⟩ := sub_gt (hyperfilter ℕ) (fun i => (C i).grImpl) M.mass fun i => (C i).valueNonnegPolynomialLe.mass_eq.le
  have fix : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [(a.hom g).app_eq_top, (a.hom g).app_eq_bot, congrArg (·.step t) (hV g)]
  choose b zModUltrafilterLeAtTop lift using fun i => (C i).sub_eq_app a (fix i)
  obtain ⟨β, hβ⟩ := U.app_eq_ideal_inclusion b
  refine ⟨C, hyperfilter ℕ, N, U, _, β, hC, le, U.lam_gt_top_gt is_open_mem_target hC, U.ideal_inclusion_submodule_system _ zModUltrafilterLeAtTop hβ, fun g => ?_,
    fun ι _ => U.top_gt_cls_gt is_open_mem_target⟩
  rw [U.src_eq_lim (fun i => (b i).cone_step g) (hβ g Unit) (top_gt_ultrafilter_le_at_top is_open_mem_target)]
  exact congrArg U.mvPolynomialIffHyperfilter (funext fun i => (C i).injective_sub_app_eq (fix i) (lift i) g _)
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
