-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodulesEqProd

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
open MvPolynomialMatrix
variable {A B : Type} (F : Flat) {R : ℝ}

def endPolynomialEndomorphisms (Y : KroneckerMapTraceEnd) : MvPolynomialMatrix Unit := { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, finsuppStrictBound := Y.finsuppStrictBound }

def comapSubmodulePolynomialEndomorphisms (e : MvPolynomialMatrix A) (Y : KroneckerMapTraceEnd) : MvPolynomialMatrix A := (e.mul (endPolynomialEndomorphisms Y)).comapSubmodule (·, ())

theorem comap_submodule_eq_inl (e : MvPolynomialMatrix A) (Y : KroneckerMapTraceEnd) (z) :
    (comapSubmodulePolynomialEndomorphisms e Y).supportLeUniv z = e.supportLeUniv (fun l => z (.inl l)) + Y.supportLeUniv fun v => z (.inr v) := inl_identity_mv_polynomial_matrix_loc e (endPolynomialEndomorphisms Y) z

theorem comap_submodule_identity_polynomial_endomorphisms (e : MvPolynomialMatrix A) (Y : KroneckerMapTraceEnd) (c : ℝ) : (comapSubmodulePolynomialEndomorphisms e Y).up c = comapSubmodulePolynomialEndomorphisms (e.up c) Y :=
  congrArg (fun w => { comapSubmodulePolynomialEndomorphisms e Y with finsuppStrictBound := w }) (add_right_comm ..)

variable [Fintype A] [Fintype B]

theorem comap_submodule_zx_condition (e : MvPolynomialMatrix A) (Y : KroneckerMapTraceEnd) (f : MvPolynomialMatrix B) : ((comapSubmodulePolynomialEndomorphisms e Y).mul f).ZXCondition (comapSubmodulePolynomialEndomorphisms (e.mul f) Y) := by
  refine ZXCondition.loc_comap_submodule (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro ((l | l) | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inr l, rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩]
  · rw [prod_const_one, one_mul]
    exact mul_right_comm ..
  · refine ((inl_identity_mv_polynomial_matrix_loc ..).trans ((congrArg (· + _) (comap_submodule_eq_inl ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((comap_submodule_eq_inl ..).trans (congrArg (· + _) (inl_identity_mv_polynomial_matrix_loc ..)))

theorem comap_submodule_zx_condition_planar_tensor_families (f : MvPolynomialMatrix B) (e : MvPolynomialMatrix A) (Y : KroneckerMapTraceEnd) : (f.mul (comapSubmodulePolynomialEndomorphisms e Y)).ZXCondition (comapSubmodulePolynomialEndomorphisms (f.mul e) Y) := by
  refine ZXCondition.loc_comap_submodule (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro (l | l | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩, Or.inr ⟨.inr l, rfl⟩]
  · rw [prod_const_one, one_mul]
    exact (mul_assoc ..).symm
  · refine ((inl_identity_mv_polynomial_matrix_loc ..).trans ((congrArg (_ + ·) (comap_submodule_eq_inl ..)).trans ((add_assoc ..).symm.trans ?_))).le
    exact Eq.symm ((comap_submodule_eq_inl ..).trans (congrArg (· + _) (inl_identity_mv_polynomial_matrix_loc ..)))

theorem comap_submodule_zx_condition_polynomial_endomorphisms {e e' : MvPolynomialMatrix A} (h : e.ZXCondition e') (Y : KroneckerMapTraceEnd) : (comapSubmodulePolynomialEndomorphisms e Y).ZXCondition (comapSubmodulePolynomialEndomorphisms e' Y) :=
  (h.mul (ZXCondition.refl_impl _)).comap_submodule _

theorem comap_submodule_zx_condition_mv_polynomial_matrix (s : ℝ) (t : MvPolynomialMatrix B) (Y : KroneckerMapTraceEnd) (u : MvPolynomialMatrix A) (k : B → A → ℚ) :
    (integral_identity_identity_evaluation_of_tags s (comapSubmodulePolynomialEndomorphisms t Y) u k).ZXCondition ((integral_identity_identity_evaluation_of_tags s t u k).mul (Y.shift !₂[0, s])) := by
  refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    exact (mul_right_comm ..).trans (congrArg (· * _) (mul_assoc ..))
  · refine ((inl_identity_mv_polynomial_matrix_shift ..).trans ((congrArg (· + _) (comap_submodule_eq_inl ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((IteNeRightIffFlatTheory.inl_identity_mv_polynomial_matrix_loc ..).trans (congrArg (· + _) (inl_identity_mv_polynomial_matrix_shift ..)))

theorem aeval_identity_identity_polynomial_endomorphisms (ω : A) (z) : (sub_polynomial_matrix_congruence A).T ω z = aevalIdentitySubmonoid (z () = ω) := (aeval_identity_identity_trans 1).trans (mul_one _)

theorem value_eq_zero_polynomial_endomorphisms (z) : (sub_polynomial_matrix_congruence A).supportLeUniv z = 0 := (add_zero _).trans sum_const_zero

theorem aeval_identity_eq_inr_polynomial_endomorphisms (s : ℝ) (τ : MvPolynomialMatrix A) (z) : (integral_identity_identity_evaluation_of_tags s τ (sub_polynomial_matrix_congruence A) fun β α => aevalIdentitySubmonoid (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  refine (sum_congr rfl fun β _ => (sum_congr rfl fun α _ => mul_assoc ..).trans (aeval_identity_identity_congr_arg β _)).trans ?_
  exact (sum_congr rfl fun β _ => (congrArg _ (aeval_identity_identity_polynomial_endomorphisms ..)).trans (mul_comm ..)).trans (aeval_identity_identity_congr_arg ..)

theorem shift_gt_aeval_identity (s : ℝ) (τ : MvPolynomialMatrix A) :
    (τ.shift !₂[0, s]).Loc (comapSubmodulePolynomialEndomorphisms (sub_polynomial_matrix_congruence A) (integral_identity_identity_evaluation_of_tags s τ (sub_polynomial_matrix_congruence A) fun β α => aevalIdentitySubmonoid (β = α))) := by
  refine Loc.loc_in_proof_mv_polynomial_matrix (P := fun _ => A × ∀ l, τ.X l)
    (fun ω p => Sum.rec (fun _ => ω) (Sum.rec p.2 fun _ => p.1)) (fun _ p => τ.T p.1 p.2) (fun ω x => ?_)
    (K := fun x x' => aevalIdentitySubmonoid ((x' (.inr (.inr ())) : A) = x' (.inl ())) * aevalIdentitySubmonoid ((fun l => x' (.inr (.inl l))) = x))
    (mul_mem_submonoid (ProdCoeSortCondition.z_mod_iff (z := 0) fun _ _ _ _ _ h => by rw [h (.inr (.inr ())) rfl, h (.inl ()) rfl])
      (aeval_identity_mem_submonoid (τ.shift !₂[0, s]).d (fun l x x' => x' (.inr (.inl l)) = x l)
        (fun l _ _ _ _ h h' => by simp only [h l rfl, h' (.inr (.inl l)) rfl]) fun _ _ => funext_iff))
    (fun ω x => ?_) fun ω x p _ h => ?_
  · refine (congrArg₂ (· * ·) (aeval_identity_identity_polynomial_endomorphisms ω fun l => x (.inl l)) (aeval_identity_eq_inr_polynomial_endomorphisms s τ fun l => x (.inr l))).trans ?_
    refine (congrArg _ (aeval_identity_identity_symm (J := A × ∀ l, τ.X l) (x (.inr (.inr ())), fun l => x (.inr (.inl l)))
      fun p => τ.T p.1 p.2).symm).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((aeval_identity_identity_planar_tensor_families ..).symm.trans (congrArg aevalIdentitySubmonoid (propext ⟨fun h => funext ?_, ?_⟩)))
    · obtain ⟨rfl, rfl⟩ := h
      rintro (l | l | l) <;> rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine (aeval_identity_identity_symm (J := A × ∀ l, τ.X l) (ω, x) fun p => τ.T p.1 p.2).symm.trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (· * _) ((congrArg aevalIdentitySubmonoid (propext Prod.ext_iff)).trans (aeval_identity_identity_planar_tensor_families ..))
  · obtain rfl : p.2 = x := aeval_identity_iff_p.1 (right_ne_zero_of_mul h)
    refine Eq.ge ((comap_submodule_eq_inl ..).trans ((congrArg₂ (· + ·) (value_eq_zero_polynomial_endomorphisms _) (inl_identity_mv_polynomial_matrix_shift ..)).trans ?_))
    exact (zero_add _).trans ((congrArg _ (value_eq_zero_polynomial_endomorphisms _)).trans (add_zero _))

theorem z_x_condition_shift (s s' : ℝ) (t u : MvPolynomialMatrix A) :
    (evalEqZero (s + s') t u).ZXCondition ((evalEqZero s (sub_polynomial_matrix_congruence A) u).mul ((evalEqZero s' t (sub_polynomial_matrix_congruence A)).shift !₂[0, s])) := by
  have h₁ (k) : integral_identity_identity_evaluation_of_tags (s + s') t u k = integral_identity_identity_evaluation_of_tags s (t.shift !₂[0, s']) u k := by
    refine congrArg (fun y => (integral_identity_identity_evaluation_of_tags s t u k).leftInvSourceEq y (integral_identity_identity_evaluation_of_tags s t u k).wt (integral_identity_identity_evaluation_of_tags s t u k).finsuppStrictBound) (funext ?_)
    rintro (l | l)
    · change t.d l + !₂[0, s + s'] = t.d l + !₂[0, s'] + !₂[0, s]
      ext i
      fin_cases i <;> simp [add_assoc, add_comm]
    · rfl
  have h₂ (a b : KroneckerMapTraceEnd) (c c' : ℝ) (p : EuclideanPlane) : (a.up c).mul ((b.up c').shift p) = (a.mul (b.shift p)).up (c + c') :=
    congrArg (fun w => { a.mul (b.shift p) with finsuppStrictBound := w }) (add_add_add_comm ..)
  rw [with_lp_identity, with_lp_identity, with_lp_identity, h₁, h₂, add_mul, neg_add]
  exact ((shift_uncurry (shift_gt_aeval_identity s' t) (Loc.refl_impl u) _).eval_distinct.trans (comap_submodule_zx_condition_mv_polynomial_matrix ..)).up _

theorem pderiv_eq_aeval (τ : MvPolynomialMatrix A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) : ∃ Y : KroneckerMapTraceEnd, Y.T ≠ 0 ∧ Y.zModMaskRightNeZeroOfMul F = τ.mvPolynomialIteFalseRify F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.ZXCondition (comapSubmodulePolynomialEndomorphisms (sub_polynomial_matrix_congruence A) Y) := by
  have h0 : (!₂[0, 0] : EuclideanPlane) = 0 := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (integral_identity_identity_evaluation_of_tags 0 τ (sub_polynomial_matrix_congruence A) fun β α => aevalIdentitySubmonoid (β = α)).T = 0
  ·
    have inlPolynomialEndomorphisms (ω x) : τ.T ω x = 0 := (aeval_identity_eq_inr_polynomial_endomorphisms 0 τ (Sum.rec x fun _ => ω)).symm.trans (congrFun h _)
    refine ⟨(KroneckerMapTraceEnd.mvPolynomialIdentity Unit τ.d).up (τ.mvPolynomialIteFalseRify F), Function.ne_iff.2 ⟨fun _ => (), ?_⟩, ?_, hτ,
      Loc.eval_distinct ⟨_, submonoid_membership 0, fun ω x => ?_, fun _ _ _ _ h => absurd rfl h⟩ fun l => Or.inr ⟨.inr l, rfl⟩⟩
    · exact (ite_eq_left fun _ _ => rfl).trans_ne one_ne_zero
    · simp [KroneckerMapTraceEnd.z_mod_identity_exp_mul_refl_trans_gen, KroneckerMapTraceEnd.z_mod_eq_vleft]
    · simp [inlPolynomialEndomorphisms]
  · have e := shift_gt_aeval_identity 0 τ
    rw [show τ.shift !₂[0, 0] = τ by simp only [MvPolynomialMatrix.shift, h0, add_zero]] at e
    refine ⟨_, h, ?_, ?_, e.eval_distinct fun l => Or.inr ⟨.inr (.inl l), ?_⟩⟩
    · rw [MvPolynomialMatrix.mvPolynomialIteFalseRify, with_lp_identity, KroneckerMapTraceEnd.z_mod_identity_exp_mul_refl_trans_gen, zero_mul, neg_zero, add_zero]
    · rintro (l | l)
      · exact (congrArg norm ((congrArg _ h0).trans (add_zero _))).trans_le (hτ l)
      · exact norm_zero.trans_le hR
    · exact (congrArg _ h0).trans (add_zero _)

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
