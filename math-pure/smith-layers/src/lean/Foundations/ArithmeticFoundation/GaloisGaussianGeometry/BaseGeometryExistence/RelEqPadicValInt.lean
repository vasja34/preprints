-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.ShiftAddBotMem
import ArithmeticFoundation.GaloisGaussianGeometry.BaseGeometryExistence.HdiagDiagonal

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.EvalIdentityCastNeZeroCondition
open SubmoduleSystem SubmoduleSystem.Sub
variable (A : ArithmeticGaussianGeometry) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem comap_submodule_eq_bot_base_geometry_existence [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toSubmoduleSystem.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.inf_comap_mem_C (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((iff_strict_sub (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.map_smul_eq_scale_padicValInt ℓ _ hK q hq, sub_eq_bot_range_gt_rel]
  exact comap_submodule_iff_s_identity.2 inf_le_right
theorem comap_submodule_eq_bot_rel_eq_padic_val_int {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toSubmoduleSystem.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := mul_eq_factorial_hdiag_diagonal ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (comap_submodule_eq_bot_base_geometry_existence A ℓ hq hX).le)
  rw [← e, ← comap_eq_v]
  exact monotone_setoid t bot_le
theorem rel_identity_base_geometry_existence {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toSubmoduleSystem.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel_identity_comap t (comap_submodule_eq_bot_rel_eq_padic_val_int A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem injective_mul_vec_rel_eq_padic_val_int {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem rel_identity_rel_eq_padic_val_int {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toSubmoduleSystem.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (mono_identity p h) (arithmetic_action_sum_mem_le p _),
    rel_identity_base_geometry_existence A ℓ (injective_mul_vec_rel_eq_padic_val_int hp) (h_ss_identity_mem _) hY]
theorem rel_eq_padic_val_int_base_geometry_existence {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.map_smul_eq_scale_padicValInt ℓ _ (h_ss_identity_mem _) q hq, rel_eq_enn_real_filtration_heights _ (Nat.cast_nonneg _)]
  simp
theorem matrix_identity_rel_eq_padic_val_int {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).comap (matrixKroneckerMatrices R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      arithmeticAction M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [arithmetic_action_eq_sum, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (arithmetic_action_sum_mem_le _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, aeval_mem_submodule_fix_sub.2 fun _ => aeval_mem_submodule_fix_sub.1 hx i, ?_⟩
    funext u
    simp [act_identity, arithmetic_action_eq_eval, arithmetic_action_identity_kronecker_matrices, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), aeval_mem_submodule_fix_sub.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using aeval_mem_submodule_fix_sub.1 hz ()
      · simpa [hk] using aeval_mem_submodule_fix_sub.1 hy k
    · have := congrFun e ()
      simp only [act_identity, arithmetic_action_eq_eval, arithmetic_action_identity_kronecker_matrices, Pi.smul_apply] at this
      simp [hact, this]
theorem rel_eq_padic_val_int {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← h_identity, rel_identity_rel_eq_padic_val_int A ℓ ha ((A.pl ℓ).T.map_mem_C b _ (h_ss_identity_mem _)) (arithmetic_action_sum_mem_le b _)]
  refine hdiag_diagonal (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.matrix_eq_s, MeasuredSubmoduleSystem.rel_eq_zero_rel_identity]
  · have hsplit : matrixKroneckerMatrices ℤ (fun _ : Unit => i) * (matrixKroneckerMatrices ℤ fun _ : Unit => i).transpose = 1 :=
      matrix_eq_one_filtration_heights (Function.injective_of_subsingleton _)
    rw [matrix_identity_rel_eq_padic_val_int, MeasuredSubmoduleSystem.rel_inf, ← MeasuredSubmoduleSystem.rel_map_comap, pow_eq_obj hsplit, rel_eq_padic_val_int_base_geometry_existence A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [pow_eq_obj hinv, MeasuredSubmoduleSystem.rel_eq_zero_rel_identity, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'

end ArithmeticProofFramework.EvalIdentityCastNeZeroCondition
