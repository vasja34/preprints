-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.SupIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem KroneckerMapTraceEnd.add_identity_flat_evaluations (a : KroneckerMapTraceEnd) (c : ℝ) (x) : (a.up c).supportLeUniv x = a.supportLeUniv x + c := (add_assoc _ _ _).symm

theorem KroneckerMapTraceEnd.ZXCondition.up {a b : KroneckerMapTraceEnd} (h : a.ZXCondition b) (c : ℝ) : (a.up c).ZXCondition (b.up c) :=
  Relation.ReflTransGen.lift (KroneckerMapTraceEnd.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.add_identity_flat_evaluations c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.add_identity_flat_evaluations c x').symm)⟩) _ _ h

theorem KroneckerMapTraceEnd.z_x_condition_eq (G : ℝ) (a : KroneckerMapTraceEnd) (wt : ∀ v, a.X v → ℝ) (finsuppStrictBound : ℝ) (h : ∀ x, (a.leftInvSourceEq a.y wt finsuppStrictBound).supportLeUniv x = a.supportLeUniv x) :
    (a.leftInvSourceEq a.y wt finsuppStrictBound).ex F G = a.ex F G :=
  KroneckerMapTraceEnd.not_not_ite_true_eq F G
    (KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).ge)

theorem KroneckerMapTraceEnd.shift_identity_planar_tensor_families (G : ℝ) (a : KroneckerMapTraceEnd) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r / G)) (a.shift_eq_z_mod F h c)).trans
      (ite_eq_right h).symm)

theorem KroneckerMapTraceEnd.refl_trans_gen_eq {F F' : Flat} (h : ExpMulCondition F F') (G : ℝ) (a : KroneckerMapTraceEnd) : a.ex F' G = a.matrixGeneralLinearGroup.ex F G := by
  rw [KroneckerMapTraceEnd.ex, KroneckerMapTraceEnd.z_mod_identity_planar_tensor_families h]
  rfl

theorem KroneckerMapTraceEnd.value_eq_zero_mv_polynomial_matrix_shift (G : ℝ) {a : KroneckerMapTraceEnd} (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

def MvPolynomialMatrix.shift (e : MvPolynomialMatrix A) (p : EuclideanPlane) : MvPolynomialMatrix A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem MvPolynomialMatrix.Loc.shift {e e' : MvPolynomialMatrix A} (h : e.Loc e') (p : EuclideanPlane) : (e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, submonoid_membership_submonoid hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem inl_identity_mv_polynomial_matrix_shift (s : ℝ) (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (k : B → A → ℚ) (z) :
    (integral_identity_identity_evaluation_of_tags s t u k).supportLeUniv z = t.supportLeUniv (fun l => z (.inl l)) + u.supportLeUniv fun l => z (.inr l) := MvPolynomialMatrix.inl_identity_mv_polynomial_matrix_loc t u z

private theorem shift_identity_mv_polynomial_matrix_shift (s : ℝ) (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (k : B → A → ℚ) (z) :
    (integral_identity_identity_evaluation_of_tags s t u k).T z = (((t.shift !₂[0, s]).mul u).natDegreeNeEval fun _ : Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)

theorem shift_uncurry {s : ℝ} {t t' : MvPolynomialMatrix B} {u u' : MvPolynomialMatrix A} (h : t.Loc t') (h' : u.Loc u') (k : B → A → ℚ) :
    (integral_identity_identity_evaluation_of_tags s t u k).MatrixTranslateIsSymmPhaseCases (integral_identity_identity_evaluation_of_tags s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').nat_degree_ne_eval fun _ : Unit => Function.uncurry k
  exact KroneckerMapTraceEnd.iff_submonoid hK (fun x => (shift_identity_mv_polynomial_matrix_shift s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (shift_identity_mv_polynomial_matrix_shift s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((shift_identity_mv_polynomial_matrix_shift s t' u' k x').symm.trans_ne h₀)

theorem z_x_condition_mv_polynomial_matrix_shift {s : ℝ} {t t' : MvPolynomialMatrix B} {u u' : MvPolynomialMatrix A} (h : t.ZXCondition t') (h' : u.ZXCondition u') (k : B → A → ℚ) :
    (integral_identity_identity_evaluation_of_tags s t u k).ZXCondition (integral_identity_identity_evaluation_of_tags s t' u' k) :=
  KroneckerMapTraceEnd.ZXCondition.trans (Relation.ReflTransGen.lift (integral_identity_identity_evaluation_of_tags s · u k)
      (fun _ _ h => shift_uncurry (MvPolynomialMatrix.loc_iff.1 h).2 (MvPolynomialMatrix.Loc.refl_impl u) k) _ _ h)
    (Relation.ReflTransGen.lift (integral_identity_identity_evaluation_of_tags s t' · k)
      (fun _ _ h => shift_uncurry (MvPolynomialMatrix.Loc.refl_impl t') (MvPolynomialMatrix.loc_iff.1 h).2 k) _ _ h')

theorem comap_submodule_identity_mv_polynomial_matrix_shift (s : ℝ) (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (φ : B' → B) (ψ : A' → A) {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    integral_identity_identity_evaluation_of_tags s (t.comapSubmodule φ) (u.comapSubmodule ψ) k' = integral_identity_identity_evaluation_of_tags s t u k := by
  refine congrArg (integral_identity_identity_evaluation_of_tags s t u k).evalIffShift (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem aeval_identity_identity_mv_polynomial_matrix_shift (s : ℝ) (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (k : B → A → ℚ) :
    integral_identity_identity_evaluation_of_tags s t u k = integral_identity_identity_evaluation_of_tags s t (u.natDegreeNeEval k) fun β β' => aevalIdentitySubmonoid (β = β') := by
  refine congrArg (integral_identity_identity_evaluation_of_tags s t u k).evalIffShift (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (aeval_identity_identity_congr_arg β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm

theorem shift_uncurry_loc {s : ℝ} (t : MvPolynomialMatrix B) {u : MvPolynomialMatrix A} {u' : MvPolynomialMatrix A'} {k : B → A → ℚ} {k' : B → A' → ℚ}
    (h : (u.natDegreeNeEval k).Loc (u'.natDegreeNeEval k')) : (integral_identity_identity_evaluation_of_tags s t u k).MatrixTranslateIsSymmPhaseCases (integral_identity_identity_evaluation_of_tags s t u' k') := by
  rw [aeval_identity_identity_mv_polynomial_matrix_shift s t u, aeval_identity_identity_mv_polynomial_matrix_shift s t u']
  exact shift_uncurry (MvPolynomialMatrix.Loc.refl_impl t) h _

theorem add_identity_mv_polynomial_matrix_shift (s : ℝ) (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (k : B → A → ℚ) (c c' : ℝ) :
    integral_identity_identity_evaluation_of_tags s (t.up c) (u.up c') k = (integral_identity_identity_evaluation_of_tags s t u k).up (c + c') :=
  congrArg ((integral_identity_identity_evaluation_of_tags s t u k).leftInvSourceEq (integral_identity_identity_evaluation_of_tags s t u k).y (integral_identity_identity_evaluation_of_tags s t u k).wt) (add_add_add_comm ..)

theorem z_x_condition_gt (s : ℝ) (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (c : ℚ) (k : B → A → ℚ) :
    (integral_identity_identity_evaluation_of_tags s t u fun β α => c * k β α).ZXCondition (integral_identity_identity_evaluation_of_tags s t u k) := by
  refine (shift_uncurry_loc t (MvPolynomialMatrix.Loc.loc_in_proof_mv_polynomial_matrix_loc (e := u.natDegreeNeEval fun β α => c * k β α) (e' := u.natDegreeNeEval k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (submonoid_membership c) (fun β x => ?_) fun _ _ _ => le_rfl)).eval_distinct
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α * u.T α x) c).symm

private theorem shift_gt_mv_polynomial_matrix_shift (s : ℝ) (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (k : B → A → ℚ) (p q : EuclideanPlane)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((integral_identity_identity_evaluation_of_tags s t u k).shift p).ZXCondition ((integral_identity_identity_evaluation_of_tags (-s) u t fun α β => k β α).shift q) := by
  refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((inl_identity_mv_polynomial_matrix_shift s t u k z).trans (Eq.symm ((inl_identity_mv_polynomial_matrix_shift (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _

theorem add_zero_fin_cases_gt (G s : ℝ) (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (k : B → A → ℚ) :
    (integral_identity_identity_evaluation_of_tags s t u k).ex F G = (integral_identity_identity_evaluation_of_tags (-s) u t fun α β => k β α).ex F G := by
  have h : (!₂[0, s] : EuclideanPlane) + 0 = !₂[0, s] := add_zero _
  have h' : (0 : EuclideanPlane) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := shift_gt_mv_polynomial_matrix_shift (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← KroneckerMapTraceEnd.shift_identity_planar_tensor_families F G _ 0, KroneckerMapTraceEnd.not_not_ite_true_eq F G (shift_gt_mv_polynomial_matrix_shift s t u k _ _ h h') h₂, KroneckerMapTraceEnd.shift_identity_planar_tensor_families]

theorem fin_cases_add_comm_eq (s : ℝ) (t : MvPolynomialMatrix B) (u : MvPolynomialMatrix A) (k : B → A → ℚ) :
    (integral_identity_identity_evaluation_of_tags s t u k).matrixGeneralLinearGroup = integral_identity_identity_evaluation_of_tags (-s) t.matrixGeneralLinearGroup u.matrixGeneralLinearGroup k := by
  refine congrArg (fun y => (integral_identity_identity_evaluation_of_tags s t u k).leftInvSourceEq y (integral_identity_identity_evaluation_of_tags s t u k).wt (integral_identity_identity_evaluation_of_tags s t u k).finsuppStrictBound) (funext ?_)
  rintro (l | l)
  · change recKroneckerTrace (t.d l + !₂[0, s]) = recKroneckerTrace (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [recKroneckerTrace, add_comm]
  · rfl

end ArithmeticProofFramework.FlatRealization
