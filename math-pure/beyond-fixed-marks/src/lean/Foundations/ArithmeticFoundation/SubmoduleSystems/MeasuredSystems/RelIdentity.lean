-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.MeasuredSubmoduleSystem
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.SizeBound
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.KroneckerMatrices

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub

variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_eq_zero_rel_identity (A : M.toSubmoduleSystem.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl

theorem rel_identity (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.matrix_eq_s, comap_one] using M.rel_map 1 A B

theorem rel_identity_anti {A B B' : M.toSubmoduleSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf, h, M.rel_inf]

theorem rel_bound_enn_real {A A' : M.toSubmoduleSystem.Sub ι} (h : A ≤ A') (B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := rel_identity_anti M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (rel_identity M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.rel_inf _ _

theorem rel_bound (A : M.toSubmoduleSystem.Sub ι) {B B' : M.toSubmoduleSystem.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf A B, ← M.rel_inf A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem rel_bound_rel_inf_comm {A A' B B' : M.toSubmoduleSystem.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (rel_bound_enn_real M hA B).trans (rel_bound M A' hB)

theorem rel_bound_trans (A B C : M.toSubmoduleSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_bound M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_inf, M.rel_inf]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_bound_enn_real M inf_le_right C)

theorem rel_bound_to_measured_submodule_system (A B C : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (rel_identity_anti M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (rel_bound_enn_real M inf_le_left B)

theorem rel_le_enn_real (A B C : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (rel_bound_enn_real M (sup_le_sup_left le_sup_right A) _).trans
    ((rel_identity M A (B ⊔ C)).trans_le (rel_bound M A le_sup_left))

theorem rel_bound_ideal_mv_power_series (A A' B B' : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_bound_trans M _ (A' ⊔ B) _).trans (add_le_add (rel_le_enn_real M _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact rel_le_enn_real M _ _ _

theorem rel_bound_tagged_functional_realization (A A' B B' : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_bound_trans M _ (A' ⊓ B) _).trans (add_le_add (rel_bound_to_measured_submodule_system M _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact rel_bound_to_measured_submodule_system M _ _ _

theorem rel_map_comap (t : Matrix κ ι R) (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap t) := by rw [← M.rel_map, rel_identity]

theorem rel_bound_finite_mass_submodule_system (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (rel_map_comap M t A _).trans_le (rel_bound M A (a_le_comap_submodule t B))

theorem rel_bound_rel_identity (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub κ) : M.rel (A.comap t) (B.comap t) ≤ M.rel A B :=
  (rel_map_comap M t _ B).ge.trans (rel_bound_enn_real M (comap_submodule_le_b t A) B)

theorem rel_identity_equiv (e : κ ≃ ι) (A B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.comap (selImpl R e)) (B.comap (selImpl R e)) = M.rel A B := by
  have top : (⊤ : M.toSubmoduleSystem.Sub ι).map (selImpl R e) = ⊤ :=
    top_unique fun y _ => sel_iff.2 ⟨y ∘ e.symm, trivial, funext fun k => by simp⟩
  rw [← rel_map_comap, comap_submodule_eq_sub, top, top_inf_eq]

theorem map_matrix_eq_product_submodules {J : Type} [Fintype J] {N : SubmoduleSystem.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.pi C).map (selImpl R fun i => (i, j)) = C j := by
  classical
  refine Sub.ext fun y => sel_iff.trans ⟨fun ⟨x, hx, e⟩ => e ▸ submodule_system_iff.1 hx j, fun hy => ?_⟩
  refine ⟨fun p => if p.2 = j then y p.1 else 0, submodule_system_iff.2 fun j' => ?_, funext fun i => by simp⟩
  by_cases h : j' = j
  · simpa [h] using hy
  · simp only [h, ite_false]
    exact (C j').1.zero_mem

theorem sub_iff_rel_identity {J : Type} [Fintype J] [DecidableEq J] {N : SubmoduleSystem.{u} R} {A B : J → N.Sub ι} {s : Finset J}
    {x} : x ∈ (Sub.pi fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.pi A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  rw [submodule_system_iff, submodule_system_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases h : j ∈ s <;> simp [h]

theorem rel_identity_decidable_eq {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toSubmoduleSystem.Sub ι) (s : Finset J) :
    M.rel (Sub.pi A) (Sub.pi fun j => if j ∈ s then A j ⊓ B j else A j) = ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using rel_eq_zero_rel_identity M _
  | insert j s hj ih =>
    have cut : (Sub.pi fun k => if k ∈ insert j s then A k ⊓ B k else A k) =
        (Sub.pi fun k => if k ∈ s then A k ⊓ B k else A k) ⊓ (B j).comap (selImpl R fun i => (i, j)) :=
      Sub.ext fun x => by
        rw [iff_iff, sub_iff_rel_identity, sub_iff_rel_identity, Finset.forall_mem_insert, comap_submodule_iff_order_on_submodules]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have le : (Sub.pi fun k => if k ∈ s then A k ⊓ B k else A k) ≤ Sub.pi A :=
      fun x hx => (sub_iff_rel_identity.1 hx).1
    rw [cut, M.rel_add inf_le_left le, ih, M.rel_inf, ← rel_map_comap, map_matrix_eq_product_submodules, Finset.sum_insert hj, add_comm]
    simp [hj]

theorem rel_identity_measured_systems {J : Type} [Fintype J] (A B : J → M.toSubmoduleSystem.Sub ι) :
    M.rel (Sub.pi A) (Sub.pi B) = ∑ j, M.rel (A j) (B j) := by
  classical
  rw [← rel_identity_decidable_eq, ← M.rel_inf, ← sub_identity_det_eq_from_cols]
  simp

theorem rel_eq_card_rel_identity (A B : M.toSubmoduleSystem.Sub κ) : M.rel (A.mvPolynomialIffEval ι) (B.mvPolynomialIffEval ι) = Fintype.card ι * M.rel A B := by
  refine (rel_identity_equiv M (Equiv.prodComm κ ι) _ _).trans ?_
  rw [rel_identity_measured_systems, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_eq_card_measured_systems (ι : Type) [Fintype ι] (U V : M.toSubmoduleSystem.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have pow : ∀ X : M.toSubmoduleSystem.Sub Unit, X.pow ι = (Sub.pi fun _ : ι => X).comap (selImpl R (Equiv.uniqueProd ι Unit)) :=
    fun X => Sub.ext fun x => by rw [aeval_mem_submodule_fix_sub, comap_submodule_iff_order_on_submodules, submodule_system_iff]; rfl
  rw [pow, pow, rel_identity_equiv, rel_identity_measured_systems, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_identity_direct_sum (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) : M.rel (A.directSum B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have left : (A.directSum B).map (selImpl R Sum.inl) = A := Sub.ext fun y => sel_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩
  have right : ((⊥ : M.toSubmoduleSystem.Sub ι).directSum B).map (selImpl R Sum.inr) = B := Sub.ext fun y => sel_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨(⊥ : M.toSubmoduleSystem.Sub ι).1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.directSum B) ((⊥ : M.toSubmoduleSystem.Sub ι).directSum B) = M.rel A ⊥ := by
    conv_rhs => rw [← left, rel_map_comap]
    refine rel_identity_anti M ?_
    simp only [direct_sum_submodules_eq_comap]
    ac_rfl
  have h₂ : M.rel ((⊥ : M.toSubmoduleSystem.Sub ι).directSum B) ⊥ = M.rel B ⊥ := by
    conv_rhs => rw [← right, rel_map_comap]
    refine rel_identity_anti M ?_
    rw [← sub_eq_bot_measured_systems, direct_sum_submodules_identity_order_on_submodules]
    simp only [direct_sum_submodules_eq_comap, inf_idem, comap_submodule_identity_order_on_submodules, inf_assoc]
  rw [M.rel_add bot_le (direct_sum_submodules_bound bot_le le_rfl), h₁, h₂]

theorem rel_identity_rel_identity_measured_systems {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toSubmoduleSystem.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i)) {A B' : M.toSubmoduleSystem.Sub ι}
    {A' B : M.toSubmoduleSystem.Sub κ} (hA : A'.1 = A.1.map g) (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  let G := Γ ⊓ A.comap (selImpl R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ (x ∘ .inr = g (x ∘ .inl)) ∧ x ∘ .inl ∈ A.1 := fun x => and_congr (hΓ x) comap_submodule_iff_order_on_submodules
  have left : G.map (selImpl R Sum.inl) = A := Sub.ext fun y => sel_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y (g y), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (selImpl R Sum.inr) = A' := Sub.ext fun y => by
    rw [sel_iff, hA]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, ((hG x).1 hx).1.symm.trans e⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨e.symm, hz⟩, rfl⟩⟩
  rw [← left, ← right, rel_map_comap, rel_map_comap]
  refine rel_identity_anti M (Sub.ext fun x => and_congr_right fun hx => ?_)
  refine comap_submodule_iff_order_on_submodules.trans (Iff.trans ?_ comap_submodule_iff_order_on_submodules.symm)
  rw [hB, ((hG x).1 hx).1, Submodule.mem_comap]

theorem rel_identity_subalgebra_end (t : Matrix κ ι M.toSubmoduleSystem.subalgebraEnd) (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.subMatrix t) B = M.rel A (B.subSubalgebraEnd t) := by
  obtain ⟨Γ, hΓ, mem⟩ := inr_iff_kill_scalar t
  exact rel_identity_rel_identity_measured_systems M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

theorem rel_identity_to_submodule_system (f : M.toSubmoduleSystem.subalgebraEnd) (A B : M.toSubmoduleSystem.Sub ι) :
    M.rel (A.subRealValuedLattice f) B = M.rel A (B.subKillScalar f) := by
  classical
  obtain ⟨Γ, hΓ, mem⟩ := inr_iff_kill_scalar (Matrix.diagonal fun _ : ι => f)
  have diag : linearMapProj (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι :=
    LinearMap.ext fun x => funext fun k => by
      rw [sum_identity_kill_scalar, Finset.sum_eq_single k (fun i _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
      simp
  rw [diag] at mem
  exact rel_identity_rel_identity_measured_systems M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

end ArithmeticProofFramework.RelAddEdistTheory
