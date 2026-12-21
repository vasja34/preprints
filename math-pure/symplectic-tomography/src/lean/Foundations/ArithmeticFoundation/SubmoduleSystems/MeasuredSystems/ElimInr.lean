-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.DepthConj
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.SubApp

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ElimCompMapPullTheory
open SubmoduleSystem Function Set
universe u


variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {c : M.RealZMODCondition} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem elim_inr_eq_injective {n : ℕ} (x : Fin n → ElimInr M) (T : M.Sub (Fin n ⊕ ι)) : ∃ (g : SubmoduleSystemSubElimInrDepthData M) (y : ι → ElimInr M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.elimBound ∧ g.natDegreeIdentity = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (selImpl R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : SubmoduleSystemSubElimInrDepthData M := ⟨n, Fintype.card ι, T.comap (selImpl R (Sum.map id e)), x⟩
  refine ⟨g, g.elimBound ∘ e, rfl, g.injective_elim_bound.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [SubmoduleSystemSubElimInrDepthData.natDegreeIdentity, ← pull_identity_measured_systems, Sum.elim_comp_map]
    rfl
  · have h := comap_submodule_eq_s (f := Sum.map (id : Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (selImpl R Sum.inl)) h, Sub.h_identity, sel_identity]
    rfl

def mvPolynomialDistinctElimInr (c : M.RealZMODCondition) {α : Type} (S : M.Sub α) : Submodule R (α → ElimInr M →₀ R) where
  carrier := {v | ValuationConditionConjCondition c (intermediateFieldGt v S)}
  zero_mem' := valuation_subring_in_proof_depth_conj.mono fun ω _ => iff_inter_identity_inter_self.2 (by rw [dep_eq_constant_coeff]; exact zero_mem _)
  add_mem' h h' := (ValuationConditionConjCondition.degree_of_le_n h h').mono fun ω hω => iff_inter_identity_inter_self.2 (by rw [add_identity_pull]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := ValuationConditionConjCondition.mono h fun ω hω => iff_inter_identity_inter_self.2 (by rw [mv_polynomial_identity_pull]; exact S.1.smul_mem r hω)

theorem iff_iff_elim_inr {α : Type} {S : M.Sub α} {v : α → ElimInr M →₀ R} : v ∈ mvPolynomialDistinctElimInr c S ↔ ValuationConditionConjCondition c (intermediateFieldGt v S) := Iff.rfl

theorem submodule_mono_eq (A B : M.Sub ι) : mvPolynomialDistinctElimInr c (A ⊓ B) = mvPolynomialDistinctElimInr c A ⊓ mvPolynomialDistinctElimInr c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨ValuationConditionConjCondition.mono h fun _ hω => hω.1, ValuationConditionConjCondition.mono h fun _ hω => hω.2⟩, fun h => ValuationConditionConjCondition.degree_of_le_n h.1 h.2⟩

theorem comap_submodule_eq_comap_elim_inr (t : Matrix κ ι R) (B : M.Sub κ) :
    mvPolynomialDistinctElimInr c (B.comap t) = (mvPolynomialDistinctElimInr c B).comap (arithmeticAction (ElimInr M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, iff_iff_elim_inr, iff_iff_elim_inr, arithmetic_action_eq_comap_submodule]

theorem arithmetic_action_bound_elim_inr (t : Matrix κ ι R) (A : M.Sub ι) :
    mvPolynomialDistinctElimInr c (A.map t) ≤ (mvPolynomialDistinctElimInr c A).map (arithmeticAction (ElimInr M →₀ R) t) ⊔ mvPolynomialDistinctElimInr c (⊥ : M.Sub κ) := by
  intro v hvImpl
  obtain ⟨n, x, V, rfl⟩ := is_unit_eq_finsupp v
  let T : M.Sub (Fin n ⊕ ι) := A.comap (selImpl R Sum.inr) ⊓ (⊥ : M.Sub κ).comap (Matrix.fromCols V (-t))
  have hT : ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ arithmeticAction M.W V (a ∘ Sum.inl) - arithmeticAction M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.comap_submodule_iff_order_on_submodules ?_
    rw [SetLike.mem_coe, Sub.submodule_system_iff_arithmetic_action, arithmetic_action_from_cols, arithmetic_action_neg, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, hform, hpre⟩ := elim_inr_eq_injective x T
  have hg : ValuationConditionConjCondition c g.pre := ValuationConditionConjCondition.mono hvImpl fun ω hω => by
    rw [iff_inter_identity_inter_self, arithmetic_action_identity_pull, lift_identity_pull] at hω
    obtain ⟨b, hb, e⟩ := Sub.spec_iff_top.1 hω
    rw [hpre, frame_iff]
    exact Sub.sel_iff.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := hform ▸ hg.nat_degree_identity
  refine Submodule.mem_sup.2 ⟨_, ⟨liftPull R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    add_sub_cancel _ _⟩
  · rw [lift_eq_pull]
    exact ((hT _).1 hω).1
  · rw [iff_inter_identity_inter_self, eval_identity_exists_lift, arithmetic_action_identity_pull, arithmetic_action_identity_pull, lift_identity_pull, lift_identity_pull]
    exact ((hT _).1 hω).2

def elimInrRealZMODCondition (c : M.RealZMODCondition) : SubmoduleSystemSubSubmoduleData M (ElimInr M →₀ R) where
  ψ := mvPolynomialDistinctElimInr c
  subSubApp := submodule_mono_eq
  hComapSubmoduleEqComap := comap_submodule_eq_comap_elim_inr
  matrixSubSubApp := arithmetic_action_bound_elim_inr

theorem iff_hform_comap_submodule {A B : M.Sub ι} : mvPolynomialDistinctElimInr c A ≤ mvPolynomialDistinctElimInr c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v hvImpl => ValuationConditionConjCondition.depth_in_proof_depth_conj hvImpl (pull_comap v h)⟩
  obtain ⟨g, y, hn, hy, hyg, hform, hpre⟩ := elim_inr_eq_injective (M := M) Fin.elim0 (A.comap (selImpl R Sum.inr))
  have hCoeffIdentityElimInr : g.natDegreeIdentity = pull y A := by rw [hform, ← pull_identity_measured_systems, Sum.elim_comp_inr]
  have hg : ValuationConditionConjCondition c g.pre := valuation_subring_in_proof_depth_conj.mono fun ω _ => by
    rw [hpre, frame_iff, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA : liftPull R y ∈ mvPolynomialDistinctElimInr c A := by rw [iff_iff_elim_inr, lift_eq_pull, ← hCoeffIdentityElimInr]; exact hg.nat_degree_identity
  have hB : ValuationConditionConjCondition c (pull y B) := lift_eq_pull y B ▸ iff_iff_elim_inr.1 (h hA)
  exact (hCoeffIdentityElimInr ▸ hB.aeval_identity_depth_conj hn (subring_pull hyg B)).congr hy

theorem surjective_iff (M : SubmoduleSystem.{u} R) (c : M.RealZMODCondition) : ∃ (N : SubmoduleSystem.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(elimInrRealZMODCondition c).cardIdentity, (elimInrRealZMODCondition c).hom, fun _ _ => (elimInrRealZMODCondition c).surjective_app,
    fun _ _ _ _ => (elimInrRealZMODCondition c).app_iff.trans iff_hform_comap_submodule⟩

end ArithmeticProofFramework.ElimCompMapPullTheory
