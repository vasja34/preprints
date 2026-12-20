-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubmoduleSystemSub
import ArithmeticFoundation.PrimePowerFiltrations.AsymptoticGeometry.DistIdentity
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.UltrafilterLeAtTop

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
open RadialMetricAction
theorem ultrafilter_le_at_top (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : ClosedAppSubAppData G M)
    (hV : ∀ g, a.linearMapIff g V = V) : ∃ (C : ℕ → M.SubAntiAntitoneCastSuccLeSuccData) (𝒰 : Ultrafilter ℕ) (N : FiniteMassSubmoduleSystem.{u} R)
      (U : UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (C i).grImpl) N) (V' : N.F) (b : ClosedAppSubAppData G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      TopComapBoundLowIdentityCastSuccLe (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe) V V' ∧ (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).SubAppConditionFiniteMassSubmoduleSystemLaxHom a b ∧
      (∀ g, b.linearMapIff g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub ι ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V)) (subFiniteMassSubmoduleSystemSub ι V')
        ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).app ι S) := ultrafilter_le_at_top_finite_mass_systems M V a hV
theorem UltrafilterSubmoduleSystemProduct.matrix_identity_closed_app_sub_app_data_triv {M N : FiniteMassSubmoduleSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteMassSubmoduleSystem.{u} R}
    (U : UltrafilterSubmoduleSystemProduct 𝒰 P N) (d : ∀ i, LaxHom M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), L2Filtration.IsOpposite ((d i).mapFiltration n) ((d i).mapFiltration n')) :
    L2Filtration.IsOpposite ((U.valueNonnegPolynomialLe d).mapFiltration n) ((U.valueNonnegPolynomialLe d).mapFiltration n') := by
  rw [L2Filtration.IsOpposite, U.app_gt, U.app_gt, ← ((U.subAppUltrafilter Unit).lim_identity (UltrafilterSubmoduleSystemProduct.of_forall_gt d n) (UltrafilterSubmoduleSystemProduct.of_forall_gt d n')).2,
    (U.subAppUltrafilter Unit).limsup_congr_mono_eq (y := fun _ => L2Filtration.const 0) h, ((U.subAppUltrafilter Unit).const_identity_mv_polynomial_iff_hyperfilter 0).2, L2Filtration.const_identity_top_comap_bound_const_data]
theorem exists_sub (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : ClosedAppSubAppData G M)
    (hV : ∀ g, a.linearMapIff g V = V) : ∃ (N : FiniteMassSubmoduleSystem.{u} R) (d : LaxHom M N) (V' : N.F) (b : ClosedAppSubAppData G N),
      TopComapBoundLowIdentityCastSuccLe d V V' ∧ d.SubAppConditionFiniteMassSubmoduleSystemLaxHom a b ∧ (∀ g, b.linearMapIff g V' = V') ∧
      (∀ n n' : M.F, L2Filtration.IsOpposite n n' → L2Filtration.PairingsCancelOnSteps n n' V → L2Filtration.IsOpposite (d.mapFiltration n) (d.mapFiltration n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub ι (d.mapFiltration V)) (subFiniteMassSubmoduleSystemSub ι V') (d.app ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := ultrafilter_le_at_top M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => U.matrix_identity_closed_app_sub_app_data_triv _ (.of_forall fun i => ?_), h₄⟩
  refine (C i).step_condition_lipschitz_with h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [h.sup_closed_inclusion.2.1, h.sup_closed_inclusion.1, hk t]
def ClosedAppSubAppData.triv (G : Type) [Group G] (M : FiniteMassSubmoduleSystem.{u} R) : ClosedAppSubAppData G M :=
  ⟨⟨fun _ => SubmoduleSystem.Hom.idImpl _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
theorem exists_exists_sub_triv (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) :
    ∃ (N : FiniteMassSubmoduleSystem.{u} R) (d : LaxHom M N) (V' : N.F), TopComapBoundLowIdentityCastSuccLe d V V' :=
  let ⟨N, d, V', _, h, _⟩ := exists_sub M V (ClosedAppSubAppData.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩
namespace TopComapBoundLowIdentityCastSuccLe
variable {M N : FiniteMassSubmoduleSystem.{u} R} {d : LaxHom M N} {V : M.F} {V' : N.F} (h : TopComapBoundLowIdentityCastSuccLe d V V')
include h
theorem matrix_identity_low_identity_eq (x : M.F) (t : ℝ≥0) : d.mapFiltration (x ⊞₂ t • V) = d.mapFiltration x ⊞₂ t • d.mapFiltration V := by
  rw [d.continuous_continuous_eq, d.continuous_continuous_eq_lipschitz_with]
  rw [d.continuous_continuous_eq_lipschitz_with, matrix_identity_cat0_geometry, matrix_identity_cat0_geometry, h.low_identity]
theorem dist_identity_closed_app_sub_app_data_triv (x y : M.F) : dist (d.mapFiltration x) (d.mapFiltration y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_ge_dist_ultrafilter_le_at_top V x y)
theorem dist_identity_cone_pairing {x y : M.F} (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) : dist (d.mapFiltration x) (d.mapFiltration y) = dist x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_identity_asymptotic_geometry (by simp only [matrix_identity_ideal_ind_rename_bind_data, e, mul_add])
  simp only [h.dist_identity_closed_app_sub_app_data_triv, flat, ciInf_const]
end TopComapBoundLowIdentityCastSuccLe
theorem SubAntiAntitoneCastSuccLeSuccData.dist_identity_cone_pairing {M : FiniteMassSubmoduleSystem.{u} R} (C : M.SubAntiAntitoneCastSuccLeSuccData) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) :
    conePairing (C.step_condition_steps_closed x) (C.step_condition_steps_closed y) = conePairing x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_identity_asymptotic_geometry (by simp only [matrix_identity_ideal_ind_rename_bind_data, e, mul_add])
  have ge := C.dist_ge hC x y
  simp only [flat, ciInf_const] at ge
  have eq : dist (C.valueNonnegPolynomialLe.mapFiltration x) (C.valueNonnegPolynomialLe.mapFiltration y) = dist x y :=
    le_antisymm (by simpa using C.valueNonnegPolynomialLe.lipschitz_with_in_proof_lipschitz_with.dist_le_mul x y) ge
  rw [← C.app_gt, ← C.app_gt, conePairing, conePairing, eq, C.valueNonnegPolynomialLe.matrix_identity_eq_lipschitz_with, C.valueNonnegPolynomialLe.matrix_identity_eq_lipschitz_with]
theorem dist_identity_finite_mass_submodule_system {M : FiniteMassSubmoduleSystem.{u} R} {V x y : M.F} (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y :=
  dist_identity_asymptotic_geometry (by simp only [matrix_identity_ideal_ind_rename_bind_data, e, mul_add])
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
