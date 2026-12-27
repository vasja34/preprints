-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OrderOnSubmodules
import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.DisjointUnion
import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.ToFunMapAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def InrInlConditionKillScalar (M : SubmoduleSystem.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem iff_end {f : M.W →ₗ[R] M.W} : M.InrInlConditionKillScalar f ↔ ∃ Γ, CompLeftFromRowsTheory.InrInlConditionDisjointUnion Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem InrInlConditionKillScalar.mul {f g : Module.End R M.W} (hf : M.InrInlConditionKillScalar f) (hg : M.InrInlConditionKillScalar g) : M.InrInlConditionKillScalar (f * g) := by
  obtain ⟨Γ, hΓ⟩ := iff_end.1 hf
  obtain ⟨Δ, hΔ⟩ := iff_end.1 hg
  exact iff_end.2 ⟨_, hΓ.mul hΔ⟩
theorem InrInlConditionKillScalar.add {f g : Module.End R M.W} (hf : M.InrInlConditionKillScalar f) (hg : M.InrInlConditionKillScalar g) : M.InrInlConditionKillScalar (f + g) := by
  obtain ⟨Γ, hΓ⟩ := iff_end.1 hf
  obtain ⟨Δ, hΔ⟩ := iff_end.1 hg
  exact iff_end.2 ⟨_, hΓ.add hΔ⟩
theorem algebra_map_end_kill_scalar (r : R) : M.InrInlConditionKillScalar (algebraMap R (Module.End R M.W) r) :=
  iff_end.2 ⟨_, CompLeftFromRowsTheory.algebra_map_end r⟩
def subalgebraEnd (M : SubmoduleSystem.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.InrInlConditionKillScalar f}
  mul_mem' := InrInlConditionKillScalar.mul
  add_mem' := InrInlConditionKillScalar.add
  algebraMap_mem' := algebra_map_end_kill_scalar
theorem linear_map_membership (f : M.subalgebraEnd) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := iff_end.1 f.2
  exact CompLeftFromRowsTheory.submodule_sub_eq hΓ.inr_iff_disjoint_union A ▸ Subtype.prop _
def Sub.subRealValuedLattice (f : M.subalgebraEnd) (A : M.Sub ι) : M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), linear_map_membership f A⟩
theorem comap_membership_measured_systems (f : M.subalgebraEnd) (A : M.Sub ι) : A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := iff_end.1 f.2
  exact CompLeftFromRowsTheory.comap_identity_disjoint_union hΓ.inr_iff_disjoint_union A ▸ Subtype.prop _
def Sub.subKillScalar (f : M.subalgebraEnd) (A : M.Sub ι) : M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), comap_membership_measured_systems f A⟩
theorem Sub.iff_iff_sub {f : M.subalgebraEnd} {A : M.Sub ι} {y} :
    y ∈ (A.subRealValuedLattice f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.iff_iff_sub_kill_scalar {f : M.subalgebraEnd} {A : M.Sub ι} {x} :
    x ∈ (A.subKillScalar f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.galois_connection_sub (f : M.subalgebraEnd) : GaloisConnection (Sub.subRealValuedLattice (ι := ι) f) (Sub.subKillScalar f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.mul_identity_kill_scalar (f g : M.subalgebraEnd) (A : M.Sub ι) : A.subRealValuedLattice (f * g) = (A.subRealValuedLattice g).subRealValuedLattice f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
theorem Sub.a_identity_kill_scalar (A : M.Sub ι) : A.subRealValuedLattice 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem Sub.bot_identity (A : M.Sub ι) : A.subRealValuedLattice 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
theorem Sub.add_bound_kill_scalar (f g : M.subalgebraEnd) (A : M.Sub ι) : A.subRealValuedLattice (f + g) ≤ A.subRealValuedLattice f ⊔ A.subRealValuedLattice g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
theorem Sub.subtype_submodule_eq (f : M.subalgebraEnd) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).subRealValuedLattice f = (A.subRealValuedLattice f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← CompLeftFromRowsTheory.arithmetic_action_eq_comp_left, Submodule.map_comp]
theorem Sub.sub_matrix_eq_kill_scalar (f : M.subalgebraEnd) (U : M.Sub Unit) : (U.pow ι).subRealValuedLattice f = (U.subRealValuedLattice f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.aeval_mem_submodule_fix_sub.2 fun i => ⟨_, Sub.aeval_mem_submodule_fix_sub.1 hx i, rfl⟩
  · choose x hx e using Sub.aeval_mem_submodule_fix_sub.1 hy
    exact ⟨fun i => x i (), Sub.aeval_mem_submodule_fix_sub.2 hx, funext fun i => congrFun (e i) ()⟩
def linearMapProj (t : Matrix κ ι M.subalgebraEnd) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem sum_identity_kill_scalar (t : Matrix κ ι M.subalgebraEnd) (x : ι → M.W) (k : κ) : linearMapProj t x k = ∑ i, (t k i).1 (x i) := by
  simp [linearMapProj]
theorem inr_iff_kill_scalar (t : Matrix κ ι M.subalgebraEnd) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = linearMapProj t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => iff_end.1 (t k i).2
  refine ⟨_, (CompLeftFromRowsTheory.subDisjointUnion Γ).2, fun x => (CompLeftFromRowsTheory.inr_iff_measured_systems hΓ x).trans ?_⟩
  simp only [funext_iff, sum_identity_kill_scalar]
theorem mem_inr_iff_mem (t : Matrix κ ι M.subalgebraEnd) (A : M.Sub ι) : A.1.map (linearMapProj t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := inr_iff_kill_scalar t
  exact CompLeftFromRowsTheory.submodule_sub_eq (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
theorem comap_membership_kill_scalar (t : Matrix κ ι M.subalgebraEnd) (B : M.Sub κ) : B.1.comap (linearMapProj t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := inr_iff_kill_scalar t
  exact CompLeftFromRowsTheory.comap_identity_disjoint_union (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
def Sub.subMatrix (t : Matrix κ ι M.subalgebraEnd) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (linearMapProj t), mem_inr_iff_mem t A⟩
def Sub.subSubalgebraEnd (t : Matrix κ ι M.subalgebraEnd) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (linearMapProj t), comap_membership_kill_scalar t B⟩
def evalDistinctEqComapSubmodule (f : M.subalgebraEnd) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem comap_submodule_iff_inr {f : M.subalgebraEnd} {x} : x ∈ (evalDistinctEqComapSubmodule f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
theorem mul_eq_sub {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.subalgebraEnd, e * e = e ∧ Sub.subRealValuedLattice e ⊤ = A ∧ Sub.subRealValuedLattice (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := CompLeftFromRowsTheory.rec_distinct h
  have fix : ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill : ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, iff_end.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
private theorem linear_map_congr_fun_eq {e : M.subalgebraEnd} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
theorem e_identity_kill_scalar {e e' : M.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e')
    (h₁ : Sub.subRealValuedLattice e (⊤ : M.Sub Unit) = Sub.subRealValuedLattice e' ⊤)
    (h₂ : Sub.subRealValuedLattice (1 - e) (⊤ : M.Sub Unit) = Sub.subRealValuedLattice (1 - e') ⊤) : e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.iff_iff_sub.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.iff_iff_sub.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha : e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb : b () - e'.1 (b ()) = w - e.1 w := congrFun hb ()
  have fix : e'.1 (e.1 w) = e.1 w := by rw [← ha, linear_map_congr_fun_eq heImpl]
  have kill : e'.1 (w - e.1 w) = 0 := by rw [← hb, map_sub, linear_map_congr_fun_eq heImpl, sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
theorem sub_iff_kill_scalar {e : M.subalgebraEnd} (he : e * e = e) (S : M.Sub ι) :
    S.subRealValuedLattice e ≤ S ↔ S = S ⊓ Sub.subRealValuedLattice e ⊤ ⊔ S ⊓ Sub.subRealValuedLattice (1 - e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : (fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      add_sub_cancel _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [linear_map_congr_fun_eq he]) hy
private theorem Sub.le_antisymm_sub_eq (f : M.subalgebraEndˣ) (A : M.Sub ι) : A.subRealValuedLattice f.1 = A.subKillScalar f⁻¹.1 := by
  refine le_antisymm ((Sub.galois_connection_sub _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.mul_identity_kill_scalar, Units.inv_mul, Sub.a_identity_kill_scalar]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
private theorem Sub.comap_submodule_identity_kill_scalar (f : M.subalgebraEnd) (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.comap t).subKillScalar f = (B.subKillScalar f).comap t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, CompLeftFromRowsTheory.arithmetic_action_eq_comp_left, Submodule.comap_comp]
theorem app_identity_finrank_le_minpoly (f : M.subalgebraEndˣ) : ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.subRealValuedLattice f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.subRealValuedLattice f.1, fun _ _ => (Sub.galois_connection_sub _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.galois_connection_sub _).l_bot⟩, fun t A => Sub.subtype_submodule_eq _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.le_antisymm_sub_eq]
    exact (Sub.galois_connection_sub _).u_inf
  · exact (Sub.le_antisymm_sub_eq f ⊤).trans (Sub.galois_connection_sub _).u_top
  · change (B.comap t).subRealValuedLattice f.1 = (B.subRealValuedLattice f.1).comap t
    simp only [Sub.le_antisymm_sub_eq, Sub.comap_submodule_identity_kill_scalar]
private theorem subalgebra_end_sub (f : M.subalgebraEnd) : CompLeftFromRowsTheory.InrInlConditionDisjointUnion (evalDistinctEqComapSubmodule f) f.1 := fun _ => comap_submodule_iff_inr
private theorem subtype_inr_iff_eq (f : M.subalgebraEnd) (A : M.Sub ι) : A.subRealValuedLattice f = CompLeftFromRowsTheory.subSelImpl (CompLeftFromRowsTheory.subMeasuredSystems ι (evalDistinctEqComapSubmodule f)) A :=
  Subtype.ext (CompLeftFromRowsTheory.submodule_sub_eq (subalgebra_end_sub f).inr_iff_disjoint_union A).symm
private theorem subtype_comap_identity_eq (f : M.subalgebraEnd) (A : M.Sub ι) :
    A.subKillScalar f = CompLeftFromRowsTheory.subComap (CompLeftFromRowsTheory.subMeasuredSystems ι (evalDistinctEqComapSubmodule f)) A :=
  Subtype.ext (CompLeftFromRowsTheory.comap_identity_disjoint_union (subalgebra_end_sub f).inr_iff_disjoint_union A).symm
theorem Hom.app_identity_kill_scalar {N : SubmoduleSystem.{u} R} (φ : M.Hom N) : ∃ ψ : M.subalgebraEnd →ₐ[R] N.subalgebraEnd,
    (∀ f, φ.app _ (evalDistinctEqComapSubmodule f) = evalDistinctEqComapSubmodule (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.subRealValuedLattice f) = (φ.app ι A).subRealValuedLattice (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.subKillScalar f) = (φ.app ι A).subKillScalar (ψ f) := by
  choose g hg using fun f : M.subalgebraEnd => (subalgebra_end_sub f).e_nn_real_identity φ
  let ψ : M.subalgebraEnd → N.subalgebraEnd := fun f => ⟨g f, iff_end.2 ⟨_, hg f⟩⟩
  have spec : ∀ {f : M.subalgebraEnd} {f' : N.subalgebraEnd} {Γ}, CompLeftFromRowsTheory.InrInlConditionDisjointUnion Γ f.1 → CompLeftFromRowsTheory.InrInlConditionDisjointUnion (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).height_eq_finrank_disjoint_union ((subalgebra_end_sub _).sub_eq hΓ ▸ h))
  have scalar : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (CompLeftFromRowsTheory.algebra_map_end r) (CompLeftFromRowsTheory.app_identity_spec φ r ▸ CompLeftFromRowsTheory.algebra_map_end r)
  have hAppEqSubEq : ∀ f, φ.app _ (evalDistinctEqComapSubmodule f) = evalDistinctEqComapSubmodule (ψ f) := fun f => (hg f).sub_eq (subalgebra_end_sub (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((subalgebra_end_sub f).mul (subalgebra_end_sub f'))
              (CompLeftFromRowsTheory.app_identity_disjoint_union_measured_systems φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((subalgebra_end_sub f).add (subalgebra_end_sub f'))
              (CompLeftFromRowsTheory.app_identity_unit φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, hAppEqSubEq, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [subtype_inr_iff_eq, subtype_inr_iff_eq, CompLeftFromRowsTheory.app_identity_h_app_eq_sub_eq, CompLeftFromRowsTheory.app_identity_disjoint_union, hAppEqSubEq]
    rfl
  · rw [subtype_comap_identity_eq, subtype_comap_identity_eq, CompLeftFromRowsTheory.app_identity_comp_left_from_rows_theory, CompLeftFromRowsTheory.app_identity_disjoint_union, hAppEqSubEq]
    rfl
end SubmoduleSystem

end ArithmeticProofFramework
