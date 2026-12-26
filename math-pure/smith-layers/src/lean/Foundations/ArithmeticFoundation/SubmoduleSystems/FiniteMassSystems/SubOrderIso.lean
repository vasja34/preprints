-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FiltrationIsometry
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.MapRelIffMapInfTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev supportLeCard (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem arithmetic_action_identity_sub_order_iso (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    arithmeticAction M.W (supportLeCard κ t) x = fun p => arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [arithmetic_action_eq_sum, Fintype.sum_prod_type, Matrix.one_apply]

theorem map_pi_submodules (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.pi Y).map (supportLeCard J t) = Sub.pi fun j => (Y j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact submodule_system_iff.2 fun j => ⟨_, submodule_system_iff.1 hx j, by rw [arithmetic_action_identity_sub_order_iso]⟩
  · choose x hx e using fun j => spec_iff_top.1 (submodule_system_iff.1 hy j)
    refine ⟨fun p => x p.2 p.1, submodule_system_iff.2 hx, ?_⟩
    rw [arithmetic_action_identity_sub_order_iso]
    exact funext fun p => congrFun (e p.2) p.1

theorem sub_identity_sub_order_iso (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.pi Y).comap (supportLeCard J t) = Sub.pi fun j => (Y j).comap t :=
  Sub.ext fun x => by simp only [submodule_system_iff_arithmetic_action, submodule_system_iff, arithmetic_action_identity_sub_order_iso]

theorem sub_iff_le {A B : M.Sub κ} (h : B ≤ A) : B.mvPolynomialIffEval ι ≤ A.mvPolynomialIffEval ι :=
  fun _ hx => sub_iff_comap_submodule_eq_direct_sum.2 fun i => h (sub_iff_comap_submodule_eq_direct_sum.1 hx i)

theorem direct_sum_submodules_identity_rel_bound (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).directSum (U.pow κ) :=
  Sub.ext fun x => by simp only [aeval_mem_submodule_fix_sub, direct_sum_submodules_iff_inl, Sum.forall]

omit [Fintype ι] in
theorem sel_eq_one_sub_order_iso [DecidableEq ι] (e : ι ≃ κ) : selImpl R e * selImpl R e.symm = 1 := by
  rw [sel_identity, e.symm_comp_self, one_identity_matrix_action_and_direct_sum]

theorem comap_submodule_eq_sel (e : ι ≃ κ) (A : M.Sub ι) : A.comap (selImpl R e) = A.map (selImpl R e.symm) := by
  classical
  exact (comap_submodule_identity (sel_eq_one_sub_order_iso e.symm) (sel_eq_one_sub_order_iso e) A).symm

theorem comap_submodule_eq_a_sub_order_iso (e : ι ≃ κ) (A : M.Sub ι) : (A.comap (selImpl R e)).comap (selImpl R e.symm) = A := by
  classical rw [comap_eq_v, sel_eq_one_sub_order_iso, comap_one]

theorem comap_submodule_iff_sub_order_iso (e : ι ≃ κ) {A B : M.Sub ι} : A.comap (selImpl R e) ≤ B.comap (selImpl R e) ↔ A ≤ B :=
  ⟨fun h => by simpa only [comap_submodule_eq_a_sub_order_iso] using monotone_setoid (selImpl R e.symm) h, monotone_setoid _⟩

def supportEqAlgebraMap (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.comap (selImpl R e)
  invFun B := B.comap (selImpl R e.symm)
  left_inv := comap_submodule_eq_a_sub_order_iso e
  right_inv := comap_submodule_eq_a_sub_order_iso e.symm
  map_rel_iff' := comap_submodule_iff_sub_order_iso e

theorem iff_sub_finite_mass_systems {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (supportEqAlgebraMap e A).1 ↔ (fun i => x (e i)) ∈ A.1 := comap_submodule_iff_order_on_submodules
theorem iff_sub_sub_order_iso {e : ι ≃ κ} {A : M.Sub κ} {x} : x ∈ ((supportEqAlgebraMap e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  comap_submodule_iff_order_on_submodules

theorem rel_identity_measured_submodule_system (N : MeasuredSubmoduleSystem.{u} R) (e : ι ≃ κ) (A B : N.toSubmoduleSystem.Sub ι) : N.rel (supportEqAlgebraMap e A) (supportEqAlgebraMap e B) = N.rel A B := by
  classical
  change N.rel (A.comap (selImpl R e)) (B.comap (selImpl R e)) = _
  rw [comap_submodule_eq_sel, comap_submodule_eq_sel, N.rel_identity_sub_bound (sel_eq_one_sub_order_iso e)]

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := supportEqAlgebraMap (Equiv.prodPUnit ι).symm
theorem mv_polynomial_iff_even {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := iff_sub_finite_mass_systems
theorem sub_identity_finite_mass_systems (A : M.Sub ι) : up ι A = Sub.pi fun _ : Unit => A :=
  Sub.ext fun _ => mv_polynomial_iff_even.trans ⟨fun h => submodule_system_iff.2 fun _ => h, fun h => submodule_system_iff.1 h ()⟩
theorem pow_le_add_sub_order_iso (U : M.Sub Unit) : up ι (U.pow ι) = U.mvPolynomialIffEval ι :=
  Sub.ext fun _ => mv_polynomial_iff_even.trans (aeval_mem_submodule_fix_sub.trans sub_iff_comap_submodule_eq_direct_sum.symm)
theorem map_matrix_identity_sub_order_iso (t : Matrix ι' ι R) (A : M.Sub ι) : up ι' (A.map t) = (up ι A).map (supportLeCard Unit t) := by
  rw [sub_identity_finite_mass_systems, sub_identity_finite_mass_systems, map_pi_submodules]
theorem comap_submodule_identity_sub_order_iso (t : Matrix ι' ι R) (A : M.Sub ι') : up ι (A.comap t) = (up ι' A).comap (supportLeCard Unit t) := by
  rw [sub_identity_finite_mass_systems, sub_identity_finite_mass_systems, sub_identity_sub_order_iso]
theorem rel_identity_sub_order_iso (N : MeasuredSubmoduleSystem.{u} R) (A B : N.toSubmoduleSystem.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B := rel_identity_measured_submodule_system N _ A B

def detEqFromCols (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := supportEqAlgebraMap ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.pi Y)
theorem iff_iff_sub_sub {Y : J → M.Sub ι} {x} : x ∈ (detEqFromCols Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 := iff_sub_finite_mass_systems.trans submodule_system_iff
theorem monotone_sub_le {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : detEqFromCols Y ≤ detEqFromCols Z := (supportEqAlgebraMap _).monotone (sub_bound_order_on_submodules h)
theorem sub_identity_map_rel_iff_map_inf_theory (U : J → M.Sub Unit) : (detEqFromCols fun j => (U j).pow ι) = (Sub.pi U).mvPolynomialIffEval ι :=
  Sub.ext fun x => by
    simp only [iff_iff_sub_sub, aeval_mem_submodule_fix_sub, sub_iff_comap_submodule_eq_direct_sum, submodule_system_iff]
    exact forall_comm
theorem rel_identity_map_rel_iff_map_inf_theory (N : MeasuredSubmoduleSystem.{u} R) (Y Z : J → N.toSubmoduleSystem.Sub ι) : N.rel (detEqFromCols Y) (detEqFromCols Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [detEqFromCols, detEqFromCols, rel_identity_measured_submodule_system, N.rel_identity_measured_systems]
theorem sub_le_sub_order_iso (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (detEqFromCols Y).map (supportLeCard (Unit × J) t) ≤ detEqFromCols fun j => (Y j).map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact iff_iff_sub_sub.2 fun j => ⟨_, iff_iff_sub_sub.1 hx j, by rw [arithmetic_action_identity_sub_order_iso]⟩

theorem sub_sup_le_sup_le (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.sub_direct_sum_submodules]
  exact sup_le_sup ((le_inf_inf_le_left_le t _ _).trans (inf_le_inf_left _ (arithmetic_action_sum_mem_le t a))) (arithmetic_action_sum_mem_le t b)

theorem direct_sum_submodules_identity_sub_order_iso (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.directSum T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).directSum (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [direct_sum_submodules_identity_rel_bound, direct_sum_submodules_identity_rel_bound, direct_sum_submodules_identity_order_on_submodules, direct_sum_submodules_identity_measured_systems]

theorem rel_eq_sub_sub_order_iso {N : FiniteMassSubmoduleSystem.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = FiniteMassSubmoduleSystem.rank (S ⊓ a) - FiniteMassSubmoduleSystem.rank (S ⊓ b) := by
  rw [N.rel_identity, ← N.rel_inf, FiniteMassSubmoduleSystem.rel_eq_sub inf_le_left, inf_assoc, inf_eq_right.2 h]

section Matrix2g
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem le_top_sub_identity_le (S : (SubmoduleSystem.sNeMass A B hBA).Sub ι) : subProductSubmodules S ≤ A.mvPolynomialIffEval ι := by
  rw [← sub_identity_product_submodules (hBA := hBA)]; exact iff_submodule_iff_sub.2 le_top
theorem sub_identity_bot_le_le (S : (SubmoduleSystem.sNeMass A B hBA).Sub ι) : B.mvPolynomialIffEval ι ≤ subProductSubmodules S := by
  rw [← sub_identity_measured_systems (hBA := hBA)]; exact iff_submodule_iff_sub.2 bot_le
theorem x_identity_product_submodules {X : M.Sub (ι × κ)} (h₁ : B.mvPolynomialIffEval ι ≤ X) (h₂ : X ≤ A.mvPolynomialIffEval ι) :
    subProductSubmodules (subSNeMass hBA X) = X := by rw [exists_sub_injective_eq, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem direct_sum_submodules_iff_inl_sub_order_iso {S : (SubmoduleSystem.sNeMass A B hBA).Sub ι} {T : (SubmoduleSystem.sNeMass A B hBA).Sub ι'} {x} :
    x ∈ (subProductSubmodules (S.directSum T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (subProductSubmodules S).1 ∧ (fun p => x (.inr p.1, p.2)) ∈ (subProductSubmodules T).1 :=
  ⟨fun ⟨h, l, r⟩ => ⟨⟨fun i => h (.inl i), l⟩, fun i => h (.inr i), r⟩,
    fun ⟨⟨h, l⟩, h', r⟩ => ⟨Sum.rec h h', l, r⟩⟩
end Matrix2g

theorem order_iso_map_sup_eq {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    subProductSubmodules (subSNeMass h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [exists_sub_injective_eq, OrderIso.map_sup, OrderIso.map_inf, pow_le_add_sub_order_iso, pow_le_add_sub_order_iso]

end ArithmeticProofFramework.MapRelIffMapInfTheory
