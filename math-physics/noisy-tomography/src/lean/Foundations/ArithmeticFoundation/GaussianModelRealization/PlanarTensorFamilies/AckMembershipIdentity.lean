-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.IocEvalIffCondition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem p_identity_ack_membership_identity (p : EuclideanPlane) : recKroneckerTrace (recKroneckerTrace p) = p := by
  ext i
  fin_cases i <;> simp [recKroneckerTrace]

theorem fin_cases_eq_ack_membership_identity (t : ℝ) (p : EuclideanPlane) : recKroneckerTrace (t • p) = t • recKroneckerTrace p := by
  ext i
  fin_cases i <;> simp [recKroneckerTrace]

theorem e_identity_ack_membership_identity (e : MvPolynomialMatrix A) : e.matrixGeneralLinearGroup.matrixGeneralLinearGroup = e :=
  congrArg (fun d => { e with d := d }) (funext fun l => p_identity_ack_membership_identity (e.d l))

theorem eval_iff_identity_ack_membership_identity (e : MvPolynomialMatrix A) (t : ℝ) : (e.evalIff t).matrixGeneralLinearGroup = e.matrixGeneralLinearGroup.evalIff t :=
  congrArg (fun d => { e.evalIff t with d := d }) (funext fun l => fin_cases_eq_ack_membership_identity t (e.d l))

theorem eqv_eq_ack_membership_identity (e : MvPolynomialMatrix A) (f : MvPolynomialMatrix B) : (e.mul f).matrixGeneralLinearGroup = e.matrixGeneralLinearGroup.mul f.matrixGeneralLinearGroup := by
  have hd : (e.mul f).matrixGeneralLinearGroup.d = (e.matrixGeneralLinearGroup.mul f.matrixGeneralLinearGroup).d := by
    funext l
    rcases l with l | l <;> rfl
  exact congrArg (fun d => { e.mul f with d := d }) hd

theorem one_point_identity_ack_membership_identity (e : MvPolynomialMatrix A) : e.up 0 = e := congrArg (fun w => { e with finsuppStrictBound := w }) (add_zero e.finsuppStrictBound)

theorem eqv_in_proof_mv_polynomial_matrix (e : MvPolynomialMatrix A) : e.Eqv e := ⟨MvPolynomialMatrix.ZXCondition.refl_impl e, MvPolynomialMatrix.ZXCondition.refl_impl e⟩

theorem eqv_in_proof {e e' : MvPolynomialMatrix A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem eqv_e {e e' e'' : MvPolynomialMatrix A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem eqv_in_proof_ack_membership_identity {e e' : MvPolynomialMatrix A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) := ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem eqv_in_proof_matrix_general_linear_group {e e' : MvPolynomialMatrix A} (h : e.Eqv e') : e.matrixGeneralLinearGroup.Eqv e'.matrixGeneralLinearGroup := ⟨h.1.matrix_general_linear_group, h.2.matrix_general_linear_group⟩

theorem eqv_in_proof_planar_tensor_families {e e' : MvPolynomialMatrix A} {f f' : MvPolynomialMatrix B} (h : e.Eqv e') (h' : f.Eqv f') : (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem eqv_e_eqv {e : MvPolynomialMatrix A} (h : e.MvPolynomialLenData) : e.matrixGeneralLinearGroup.MvPolynomialLenData := eqv_e (eqv_in_proof_matrix_general_linear_group h) MvPolynomialMatrix.add_zero_sum_const_zero

theorem le_antisymm_matrix_eq (hG : 0 < G) {t t' u u' : MvPolynomialMatrix A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (evalEqZero s t u).ex F G = (evalEqZero s t' u').ex F G :=
  le_antisymm ((matrix_in_proof_comap_submodule ht.1 hu.1).sum_le_card F hG) ((matrix_in_proof_comap_submodule ht.2 hu.2).sum_le_card F hG)

theorem le_antisymm_eq (hG : 0 < G) {b b' : κ → MvPolynomialMatrix A} {a a' : ι → MvPolynomialMatrix A} (hb : ∀ k, (b k).Eqv (b' k))
    (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) : (adjoinIdentity s b a m).ex F G = (adjoinIdentity s b' a' m).ex F G :=
  le_antisymm ((matrix_comap_submodule (fun k => (hb k).1) (fun i => (ha i).1) m).sum_le_card F hG)
    ((matrix_comap_submodule (fun k => (hb k).2) (fun i => (ha i).2) m).sum_le_card F hG)

theorem transpose_identity_matrix_eq (hm : ExpMulCondition F F') (t u : MvPolynomialMatrix A) : (evalEqZero s t u.matrixGeneralLinearGroup).ex F G = (evalEqZero s u t.matrixGeneralLinearGroup).ex F' G := by
  rw [← adjoin_identity_identity, ← adjoin_identity_identity, transpose_identity hm, Matrix.transpose_one]
  simp only [e_identity_ack_membership_identity]

theorem shift_unfold_le (hG : 0 < G) {τ : MvPolynomialMatrix A} (hτ : τ.mvPolynomialIteFalseRify F ≤ 0) (u : MvPolynomialMatrix A) :
    (evalEqZero s τ u).ex F G ≤ (evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).ex F G := by
  have hCutEqMin : ((evalEqZero 0 τ (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold KroneckerMapTraceEnd.ex
    split_ifs with h
    · exact zero_le_one
    · rw [KroneckerMapTraceEnd.shift_eq_z_mod F (evalEqZero 0 τ (MvPolynomialMatrix.sub_polynomial_matrix_congruence A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  refine ((z_x_condition_shift_tag_kronecker_map s τ u).sum_le_card F hG).trans ?_
  rw [KroneckerMapTraceEnd.mul_identity_exp_mul_refl_trans_gen]
  exact mul_le_of_le_one_right (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F G _) hCutEqMin

theorem tendsto_filter_ack_membership_identity {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (isHomogeneousEqMatrix 𝒟 𝒱 : Filter (D × S)) 𝒱 :=
  fun _ hp => filter_iff_ultrafilter_rec.2 (Eventually.of_forall fun _ => hp)

theorem elim_distinct_le_at_top_ack_membership_identity : (elimDistinct : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable {C R : Type} (r : CardMonoCondition C R)

theorem ack_membership_identity (c : C) (k : R) : r.matrixGeneralLinearGroup.ackMembership ⟨c, 0⟩ ⟨k, 0⟩ = r.ackMembership ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp only [PreorderMatrixColTagData.ackMembership, PreorderMatrixColTagData.tag_identity, Matrix.transpose_one, Function.comp_def, Tag.existsCharZeroIsAlgClosed, neg_zero]

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
