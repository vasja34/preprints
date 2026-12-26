-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.Trunc

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open SubmoduleSystem SubmoduleSystem.Sub

section ElimRowCondition
variable {u : Matrix (Fin 2) (Fin 2) K}

private def dist_bound_pull_eq_sum (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (rowPolynomial u 0 ^ (j : ℕ) * rowPolynomial u 1 ^ (e - 1 - j)).coeff i

private theorem coeff_identity_pull_eq_sum (hu : u 0 1 = 0) (i j n : ℕ) : (rowPolynomial u 0 ^ j * rowPolynomial u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (rowPolynomial u 1 ^ n).coeff (i - j) else 0 := by
  rw [rowPolynomial, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]

private theorem trunc_eq_dist_bound (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * symPowMatrix u e = dist_bound_pull_eq_sum u q e * trunc K q e := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨i, i.2.trans_le h⟩
    (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'.symm), zero_mul]) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'), mul_zero]) (by simp)]
    simp [trunc, symPowMatrix, dist_bound_pull_eq_sum]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [trunc, ite_eq_right fun e' : (k : ℕ) = j => hj (e' ▸ k.2), mul_zero]]
    rw [symPowMatrix, coeff_identity_pull_eq_sum hu, ite_eq_right (by have := i.2; simp only; omega), mul_zero]

private theorem dist_bound_ne_zero (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (dist_bound_pull_eq_sum u q e).det ≠ 0 := by
  rw [Matrix.det_fin_two, hu, zero_mul, sub_zero] at hd
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [dist_bound_pull_eq_sum, coeff_identity_pull_eq_sum hu, ite_eq_right (not_le.2 (show (i : ℕ) < j from hij))]]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [dist_bound_pull_eq_sum, coeff_identity_pull_eq_sum hu, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  simpa [rowPolynomial] using ⟨fun h => absurd h (left_ne_zero_of_mul hd), fun h => absurd h (right_ne_zero_of_mul hd)⟩

private theorem dist_bound_bound_pull_eq_sum (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (piSubspace fun i : Fin q => X i).map (dist_bound_pull_eq_sum u q e) ≤ piSubspace fun i : Fin q => X i := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iff_equiv_identity _ _).2 fun i => ?_
  have sum : (fun _ : Unit => arithmeticAction M.W (dist_bound_pull_eq_sum u q e) x i) = ∑ j, dist_bound_pull_eq_sum u q e i j • fun _ : Unit => x j := by
    funext _
    simp [arithmetic_action_eq_sum]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : (j : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hj ((iff_equiv_identity _ _).1 hx j))
  · rw [dist_bound_pull_eq_sum, coeff_identity_pull_eq_sum hu, ite_eq_right hj, zero_smul]
    exact Submodule.zero_mem _

private theorem mul_bound_in_proof_pull_eq_sum (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.truncInProof (u * g) q X ≤ 𝔟.truncInProof g q X := by
  have hg' : (u * g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hg
  have mono := 𝔟.monotone_gt_comap_submodule hg' q
  rw [SaturatedFamily.truncInProof, inf_comm, SaturatedFamily.supportMemIdeal, CompleteRankLattice.inf_le_inf_left_rel_bound_eq mono.directed_le]
  refine (CompleteRankLattice.is_lub_gt (monotone_const.inf mono).directed_le).2 ?_
  rintro _ ⟨e, rfl⟩
  refine (RealValuedLattice.strict_monotone_le (inf_le_inf_left _ (mono (le_max_left e q)))).trans ?_
  have ker : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (dist_bound_pull_eq_sum u q (max e q)) ⊥ = ⊥ :=
    comap_submodule_eq_bot (Matrix.nonsing_inv_mul _ (dist_bound_ne_zero hu hd q _).isUnit)
  rw [FiniteMassSubmoduleSystem.sub_card_eq, ← FiniteMassSubmoduleSystem.sub_inf_bot_eq ker, SaturatedFamily.truncInProof, inf_comm (𝔟.supportMemIdeal g q)]
  refine RealValuedLattice.strict_monotone_le ((le_inf_inf_le_left_le _ _ _).trans (inf_le_inf (dist_bound_bound_pull_eq_sum hu q _ hX) ?_))
  refine le_iSup_of_le (max e q) ?_
  rw [Sub.h_identity, ← trunc_eq_dist_bound hu (le_max_right e q), ← Sub.h_identity, matrix_identity_with_bot_homogenize, ← Sub.comap_eq_v]
  exact Sub.mono_identity _ (comap_submodule_le_b _ _)

private theorem matrix_nonsing_inv_mul_cancel_right_le (𝔟 : SaturatedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.truncInProof g' q X ≤ 𝔟.truncInProof g q X := by
  have e : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  have hd : (g' * g⁻¹).det ≠ 0 := fun h0 => hg' (by rw [e, Matrix.det_mul, h0, zero_mul])
  rw [e]
  exact mul_bound_in_proof_pull_eq_sum 𝔟 hg hu hd q hX

theorem SaturatedFamily.hg_matrix_eq_pull_eq_sum (𝔟 : SaturatedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.truncInProof g' q X = 𝔟.truncInProof g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by rw [h, zero_smul, Pi.zero_apply])
  exact le_antisymm (matrix_nonsing_inv_mul_cancel_right_le 𝔟 hg hg' h q hX)
    (matrix_nonsing_inv_mul_cancel_right_le 𝔟 hg' hg (a := a⁻¹) (by rw [h, inv_smul_smul₀ ha]) q hX)
end ElimRowCondition

theorem app_identity_pull_eq_sum {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (piSubspace A) = piSubspace (M := N) fun j => φ.app Unit (A j) := by
  simp only [piSubspace, ← Finset.inf_univ_eq_iInf, φ.app_eq_inf]
  exact congrArg _ (funext fun j => φ.app_comap _ _)

theorem SaturatedFamily.app_matrix_pull_eq_sum (𝔟 : SaturatedFamily M) {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).truncInProof g q (fun i => φ.app Unit (X i)) = 𝔟.truncInProof g q X := by
  rw [SaturatedFamily.truncInProof, SaturatedFamily.truncInProof, 𝔟.app_identity_pull_eq_fam φ hφ, ← app_identity_pull_eq_sum φ fun i : Fin q => X i, ← φ.app_identity, app_i_sup_congr φ hφ]

private theorem add_lt_top {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)

private theorem frame_iff {p m : ℕ} (a : GradedFamily M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, add_lt_top j r⟩) ∈ (a m).1 := by
  rw [GradedFamily.pull, FiniteMassSubmoduleSystem.iff_i_inf_le_of_finite]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (arithmeticAction M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, add_lt_top j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [arithmetic_action_identity_s_identity (fun j => ⟨p * j + r, add_lt_top j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

theorem SaturatedFamily.pull_eq_sum (𝔟 : SaturatedFamily M) (Λ : Frobenius K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).truncInProof (toZeroMatrix s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.truncInProof (toZeroMatrix (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, add_lt_top j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  simp only [SaturatedFamily.truncInProof]
  rw [← FiniteMassSubmoduleSystem.submodule_system_eq_sum, ← FiniteMassSubmoduleSystem.comap_submodule_sel e, 𝔟.pull_eq_fam]
  congr 1
  refine a_eq_b fun x => ?_
  rw [comap_submodule_iff_order_on_submodules, Sub.submodule_system_iff]
  simp only [Sub.iff_iff, frame_iff, iff_equiv_identity, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, add_lt_top j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j

end BinaryForms
end ArithmeticProofFramework
