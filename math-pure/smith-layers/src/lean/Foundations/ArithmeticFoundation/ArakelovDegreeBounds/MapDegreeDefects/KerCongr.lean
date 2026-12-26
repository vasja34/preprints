-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import ArithmeticFoundation.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.KroneckerMatrices
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubBound
import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace MatrixDegreeCalculus
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem one_identity_red_bound [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_eq_zero_ker_congr : intMatrixCast ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem cast_identity_red_bound [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem cast_identity_ker_congr (s t : Matrix κ ι ℤ) : intMatrixCast ℚ (s - t) = intMatrixCast ℚ s - intMatrixCast ℚ t := Matrix.map_sub _ Int.cast_sub _ _

theorem matrix_identity_matrix (q : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by ext; simp

theorem matrix_identity_ker_congr (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    intMatrixCast ℚ (fromCols t t') = fromCols (intMatrixCast ℚ t) (intMatrixCast ℚ t') := Matrix.fromCols_map _ _ _

theorem matrix_eq_from_rows (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    intMatrixCast ℚ (fromRows t t') = fromRows (intMatrixCast ℚ t) (intMatrixCast ℚ t') := Matrix.fromRows_map _ _ _

theorem matrix_identity_map_degree_defects (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    intMatrixCast ℚ (fromBlocks t 0 0 t') = fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
  simp [intMatrixCast, Matrix.fromBlocks_map]

theorem injective_matrix_ker_congr : Function.Injective (intMatrixCast ℚ : Matrix κ ι ℤ → _) := Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem value_pos_ker_congr (t : Matrix κ ι ℚ) : 0 < denMatrix t := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem matrix_eq_den_matrix (t : Matrix κ ι ℚ) : intMatrixCast ℚ (matrixMapDegreeDefects t) = (denMatrix t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ denMatrix t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have int : (denMatrix t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [map_apply, matrixMapDegreeDefects, Matrix.smul_apply, smul_eq_mul, int, Rat.num_intCast]

theorem finite_place_eq_algebra_map (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ intMatrixCast ℚ u = (q : ℚ) • t :=
  ⟨denMatrix t, matrixMapDegreeDefects t, by exact_mod_cast (value_pos_ker_congr t).ne', by exact_mod_cast matrix_eq_den_matrix t⟩

theorem q_ne_matrix (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ intMatrixCast ℚ u = (q : ℚ) • t ∧ intMatrixCast ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, h⟩ := finite_place_eq_algebra_map t
  obtain ⟨q', u', hq', h'⟩ := finite_place_eq_algebra_map t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [matrix_identity_matrix, h, smul_smul, Int.cast_mul, mul_comm]
  · rw [matrix_identity_matrix, h', smul_smul, Int.cast_mul]

section Ring
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem arithmetic_action_identity_map_degree_defects (h : X ≤ comap (t - t') ⊥) {x} (hx : x ∈ X.1) : arithmeticAction M.W t x = arithmeticAction M.W t' x := by
  have := sub_iff_s_identity.1 (submodule_system_iff_arithmetic_action.1 (h hx))
  rwa [arithmetic_action_identity_matrix_action_and_direct_sum_submodule, sub_eq_zero] at this

theorem coe_injective_image_congr_eq (h : X ≤ comap (t - t') ⊥) : X.map t = X.map t' :=
  a_eq_b fun _ => exists_congr fun _ => and_congr_right fun hx => by rw [arithmetic_action_identity_map_degree_defects h hx]

theorem ker_congr (h : X ≤ comap (t - t') ⊥) : X ⊓ comap t ⊥ = X ⊓ comap t' ⊥ :=
  a_eq_b fun _ => and_congr_right fun hx => submodule_system_iff_arithmetic_action.trans (arithmetic_action_identity_map_degree_defects h hx ▸ submodule_system_iff_arithmetic_action.symm)

theorem snd_direct_sum_inf_ker [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.directSum X' ⊓ comap (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ comap t' (X.map t) := a_eq_b fun y => by
  simp only [spec_iff_top, iff_iff, direct_sum_submodules_iff_inl, submodule_system_iff_arithmetic_action, sub_iff_s_identity, arithmetic_action_from_cols, arithmetic_action_eq_zero, arithmetic_action_eq_eval, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, e⟩, rfl⟩
    exact ⟨h', _, X.1.neg_mem h, by rw [map_neg, neg_eq_iff_add_eq_zero, e]⟩
  · rintro ⟨h', x, h, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem h, h'⟩, ?_⟩, rfl⟩
    change arithmeticAction M.W t (-x) + arithmeticAction M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem direct_sum_submodules_eq_comap_ker_congr [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.directSum X' ⊓ comap (fromCols t t') ⊥ ⊓ comap (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ comap t ⊥).directSum ⊥ := a_eq_b fun x => by
  simp only [iff_iff, direct_sum_submodules_iff_inl, submodule_system_iff_arithmetic_action, sub_iff_s_identity, arithmetic_action_from_cols, arithmetic_action_eq_zero, arithmetic_action_eq_eval, zero_add]
  refine and_congr_left fun e => ?_
  simp only [e, map_zero, add_zero, X'.1.zero_mem, and_true]

theorem direct_sum_inf_ker_blocks (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.directSum X' ⊓ comap (fromBlocks t 0 0 t') ⊥ = (X ⊓ comap t ⊥).directSum (X' ⊓ comap t' ⊥) := a_eq_b fun x => by
  simp only [iff_iff, direct_sum_submodules_iff_inl, submodule_system_iff_arithmetic_action, sub_iff_s_identity, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_eq_zero, add_zero, zero_add,
    funext_iff (f := Sum.elim _ _), Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  exact and_and_and_comm.trans (and_congr (and_congr_right fun _ => funext_iff.symm)
    (and_congr_right fun _ => funext_iff.symm))
end Ring

variable {A : ArithmeticGaussianGeometry} {S : A.M.Sub ι}

theorem support_monomial_eq_step {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intMatrixCast ℚ u = q • t)
    (S : A.M.Sub ι) : rationalImage u S = S.map t := by rw [rationalImage, h, smul_mem_map_smul_eq hq.isUnit]

theorem ideal_eq_ring_hom {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intMatrixCast ℚ u = q • t)
    (S : A.M.Sub ι) : restrictedKernel u S = S ⊓ comap t ⊥ := by rw [restrictedKernel, h, comap_smul_of_is_unit hq.isUnit]

theorem eval_distinct_identity (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage (s * t) S = rationalImage s (rationalImage t S) := by
  rw [rationalImage, cast_identity_red_bound, ← SubmoduleSystem.Sub.h_identity]

theorem eval_distinct_identity_ker_congr (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    rationalImage t (restrictedKernel (s * t) S) = restrictedKernel s (rationalImage t S) := by rw [restrictedKernel, cast_identity_red_bound, ← comap_eq_v, rationalImage, map_inf_comap]

theorem submodule_system_identity_ker_congr (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : restrictedKernel t (restrictedKernel (s * t) S) = restrictedKernel t S := by
  rw [restrictedKernel, restrictedKernel, cast_identity_red_bound, ← comap_eq_v, inf_assoc, ← comap_submodule_identity_order_on_submodules, inf_bot_eq]

omit [Fintype κ] in
theorem arithmetic_action_identity_ker_congr (e : ι ≃ κ) (x : ι → A.M.W) : arithmeticAction A.M.W (reindexMatrix ℚ e) x = fun k => x (e.symm k) :=
  arithmetic_action_identity_s_identity e.symm _ (fun k => by simp [reindexMatrix]) (fun k i h => by simp [reindexMatrix, ← Equiv.eq_symm_apply, h]) x

theorem iff_sub {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (reindexSubspace e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [arithmetic_action_identity_ker_congr] using hz
  · exact fun h => ⟨_, h, by simp [arithmetic_action_identity_ker_congr]⟩

theorem arithmetic_action_eq_inl (x : ι ⊕ κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) x = fun i => x (.inl i) :=
  arithmetic_action_identity_s_identity Sum.inl _ (fun k => by simp [projLeftMatrix]) (fun k i h => by simp [projLeftMatrix, h]) x

omit [Fintype ι] in
theorem arithmetic_action_cast_ring_hom (x : κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  ext (i | k) <;> simp [arithmetic_action_eq_sum, inclRightMatrix]

omit [Fintype ι] [Fintype κ] in
theorem elim_eq_x {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

theorem matrix_eq_eval_distinct (X : A.M.Sub (ι ⊕ κ)) : restrictedKernel (projLeftMatrix ι κ) X = directSumSubspace ⊥ (flat X) := a_eq_b fun x => by
  simp only [iff_iff, submodule_system_iff_arithmetic_action, direct_sum_submodules_iff_inl, sub_iff_s_identity, arithmetic_action_eq_inl, arithmetic_action_cast_ring_hom]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [← h, elim_eq_x]

theorem eval_distinct_eq_bot (X : A.M.Sub κ) : rationalImage (inclRightMatrix ι κ) X = directSumSubspace ⊥ X := a_eq_b fun y => by
  simp only [spec_iff_top, direct_sum_submodules_iff_inl, sub_iff_s_identity, arithmetic_action_cast_ring_hom]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by rw [← e, elim_eq_x]⟩

theorem submatrix_identity_ker_congr (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (reindexSubspace e S).map (t.submatrix f.symm e.symm) = reindexSubspace f (S.map t) := by
  refine Subtype.ext ?_
  simp only [coe_map_subspace, ← Submodule.map_comp]
  congr 1
  ext1 x
  simp [arithmetic_action_identity_ker_congr, arithmetic_action_identity_function, Function.comp_def]

theorem comap_submodule_identity_ker_congr (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    reindexSubspace e S ⊓ comap (t.submatrix f.symm e.symm) ⊥ = reindexSubspace e (S ⊓ comap t ⊥) := a_eq_b fun x => by
  simp only [iff_iff, iff_sub, submodule_system_iff_arithmetic_action, sub_iff_s_identity, arithmetic_action_identity_function, Equiv.symm_symm, funext_iff, Function.comp_def,
    Pi.zero_apply]
  exact and_congr_right fun _ => f.symm.forall_congr_right (q := fun k => arithmeticAction A.M.W t (fun i => x (e i)) k = 0)

theorem sub_matrix_eq_ker_congr (e : ι ≃ κ) (S : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank (reindexSubspace e S) = FiniteMassSubmoduleSystem.rank S := by
  have : S ⊓ comap (reindexMatrix ℚ e) ⊥ = ⊥ := le_bot_iff.1 fun x hx => by
    have h := sub_iff_s_identity.1 (submodule_system_iff_arithmetic_action.1 hx.2)
    rw [arithmetic_action_identity_ker_congr] at h
    exact funext fun i => by simpa using congrFun h (e i)
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (reindexMatrix ℚ e) S, this, FiniteMassSubmoduleSystem.rank_bot, add_zero]

variable (d : ArakelovDegree A)

theorem deg_identity_map_degree_defects (e : ι ≃ κ) (hS : A.IsStepGenerated S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [← d.reindex e S hS]
  exact congrArg _ (a_eq_b fun x => (h x).trans iff_sub.symm)

theorem deg_eq_zero_map_degree_defects [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have hS : A.IsStepGenerated S := s_identity_lattice_systems_and_degrees ⊥ S ▸ sub_in_proof_lattice_systems_and_degrees
  have h := d.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (submodule_system_direct_sum_submodules hS hS)
  rw [s_identity_lattice_systems_and_degrees (reindexSubspace _ _) S, d.directSum S S hS hS] at h
  linarith

theorem sub_eq_deg (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.IsStepGenerated (S j)) →
    d.deg (pi S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι, (∀ j, A.IsStepGenerated (S j)) →
    d.deg (pi S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg_identity_map_degree_defects d ((Equiv.refl ι).prodCongr e) (submodule_system_sub_sub_hi fun j => hS (e j)) fun x => ?_
    rw [submodule_system_iff, submodule_system_iff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (deg_eq_zero_map_degree_defects d _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.IsStepGenerated (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← d.directSum _ _ (hS none) (submodule_system_sub_sub_hi hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg_identity_map_degree_defects d e (submodule_system_direct_sum_submodules (hS none) (submodule_system_sub_sub_hi hS')) fun x => ?_
    rw [submodule_system_iff, direct_sum_submodules_iff_inl, submodule_system_iff, Option.forall]
    rfl

theorem deg_identity_ker_congr {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsStepGenerated (U j)) : d.deg (BinaryForms.piSubspace U) = ∑ j, d.deg (U j) := by
  rw [← sub_eq_deg d ι U h]
  refine deg_identity_map_degree_defects d (Equiv.uniqueProd ι Unit) (submodule_system_sub_sub_hi h) fun x => ?_
  rw [BinaryForms.iff_equiv_identity, submodule_system_iff]
  rfl

theorem deg_eq_zero : d.deg (⊥ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊥ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ sub_in_proof_lattice_systems_and_degrees) (by
    simpa [FiniteMassSubmoduleSystem.rank_bot] using d.step ⊥ A.sub_membership_gaussian_models)
  have e : (⊥ : A.M.Sub ι) = BinaryForms.piSubspace fun _ => ⊥ := a_eq_b fun x => by
    simp only [BinaryForms.iff_equiv_identity, sub_iff_s_identity, funext_iff, forall_const, Pi.zero_apply]
  rw [e, deg_identity_ker_congr d fun _ => sub_in_proof_lattice_systems_and_degrees, unit, Finset.sum_const_zero]

theorem deg_eq_zero_ker_congr : d.deg (⊤ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊤ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ sub_in_proof_is_step_generated) (by
    simpa [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass] using d.step ⊤ A.sub_membership_gaussian_geometry)
  have e : (⊤ : A.M.Sub ι) = BinaryForms.piSubspace fun _ => ⊤ := a_eq_b fun x => by
    simp only [BinaryForms.iff_equiv_identity, x_mem_sub, implies_true]
  rw [e, deg_identity_ker_congr d fun _ => sub_in_proof_is_step_generated, unit, Finset.sum_const_zero]

end MatrixDegreeCalculus
end ArithmeticProofFramework
