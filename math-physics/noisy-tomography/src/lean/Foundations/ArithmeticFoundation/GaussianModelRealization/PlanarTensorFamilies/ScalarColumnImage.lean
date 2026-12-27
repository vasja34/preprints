-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Sym

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory

variable (F : Flat) {A B ι : Type}

open Classical in
theorem loc_gt_scalar_column_image [Fintype ι] (E : MvPolynomialMatrix B) :
    (MvPolynomialMatrix.detEqFromCols fun _ : ι => E).Loc (E.lab Prod.snd Prod.fst fun o : Option E.L => o.elim 0 E.d) := by
  let n (i : ι) (y : ∀ v, E.X v) : ∀ v, (E.lab (Prod.snd : ι × B → B) Prod.fst
      fun o : Option E.L => o.elim 0 E.d).X v := Sum.rec y fun _ => i
  let φ (x : ∀ v, (E.lab (Prod.snd : ι × B → B) Prod.fst fun o : Option E.L => o.elim 0 E.d).X v) :
      ∀ o, (MvPolynomialMatrix.detEqFromCols fun _ : ι => E).X o :=
    Option.rec (x (.inr none)) fun p => if x (.inr (some p.2)) = p.1 then some (x (.inl p.2)) else none
  have hφ (i y) : φ (n i y) = MvPolynomialMatrix.supIdentity (fun _ => E) i y := (MvPolynomialMatrix.iff_sup_identity _).2
    ⟨rfl, fun j v hj => ite_eq_right hj.symm, fun v => ite_eq_left rfl⟩
  refine MvPolynomialMatrix.Loc.loc_in_proof_mv_polynomial_matrix (fun ω => n ω.1) (fun ω => E.T ω.2) (fun ω x => ?_)
    (aeval_identity_mem_submonoid (MvPolynomialMatrix.detEqFromCols fun _ : ι => E).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, MvPolynomialMatrix.sup_identity_identity_mv_polynomial_matrix]) fun ω x y _ h => ?_
  · refine (congrArg _ (aeval_identity_identity_congr_arg _ (E.T ω.2)).symm).trans
      ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((aeval_identity_identity_planar_tensor_families _ _).symm.trans (congrArg aevalIdentitySubmonoid (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (v | v)
      exacts [congrFun h.2 v, h.1 v]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | p
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (i : ι) (a : E.X p.2) => if i = p.1 then some a else none)
          (h' (.inr (some p.2)) rfl) (h' (.inl p.2) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (aeval_identity_iff_p.1 h).trans (hφ _ _)
    exact ((MvPolynomialMatrix.sup_identity_identity_det_eq_from_cols (a := fun _ => E) y).trans (MvPolynomialMatrix.lab_eq_inl E Prod.snd Prod.fst _ (n ω.1 y)).symm).le

def split {n : ℕ} (i : Fin (n + 1)) (ω : Fin (n + 1) → A) : A × (Fin n → A) := (ω i, fun p => ω (i.succAbove p))

theorem product_submodules_gt_succ_above {n : ℕ} (e : Fin (n + 1) → MvPolynomialMatrix A) (i : Fin (n + 1)) :
    (MvPolynomialMatrix.productSubmodules e).ZXCondition (((e i).mul (MvPolynomialMatrix.productSubmodules fun p => e (i.succAbove p))).comapSubmodule (split i)) := by
  refine (MvPolynomialMatrix.Loc.loc_in_proof_mv_polynomial_matrix_loc (e := MvPolynomialMatrix.productSubmodules e) (e' := ((e i).mul (MvPolynomialMatrix.productSubmodules fun p => e (i.succAbove p))).comapSubmodule (split i))
    (fun z => Sum.rec (fun v => z ⟨i, v⟩) fun p => z ⟨i.succAbove p.1, p.2⟩) ?_ (fun _ => 1) (submonoid_membership 1)
    (fun ω z => ?_) fun _ z _ => ?_).eval_distinct ?_
  · rintro (v | p) x₁ x₂ h
    exacts [h ⟨i, v⟩ rfl, h ⟨i.succAbove p.1, p.2⟩ rfl]
  · exact (Fin.prod_univ_succAbove _ i).trans (one_mul _).symm
  · refine ge_of_eq ((MvPolynomialMatrix.inl_identity_mv_polynomial_matrix_loc (e i) (MvPolynomialMatrix.productSubmodules fun p => e (i.succAbove p)) _).trans ?_)
    exact (congrArg _ (MvPolynomialMatrix.product_submodules_eq_sum ..)).trans ((MvPolynomialMatrix.product_submodules_eq_sum e z).trans (Fin.sum_univ_succAbove _ i)).symm
  · rintro ⟨j, v⟩
    induction j using i.succAboveCases with
    | x => exact Or.inr ⟨.inl v, rfl⟩
    | p p => exact Or.inr ⟨.inr ⟨p, v⟩, rfl⟩

variable [Fintype A] (c : MvPolynomialMatrix A) (n : ℕ) (l : ℝ)

open Classical in
abbrev scalarColumnImage (i : Fin (n + 1)) : MvPolynomialMatrix (Fin (n + 1) → A) := MvPolynomialMatrix.productSubmodules fun p => if p = i then MvPolynomialMatrix.sub_polynomial_matrix_congruence A else c

abbrev productSubmodulesScalarColumnImage : MvPolynomialMatrix (A × (Fin n → A)) := (MvPolynomialMatrix.sub_polynomial_matrix_congruence A).mul (MvPolynomialMatrix.productSubmodules fun _ : Fin n => c)

theorem scalar_column_image_zx_condition (i : Fin (n + 1)) : (scalarColumnImage c n i).ZXCondition ((productSubmodulesScalarColumnImage c n).comapSubmodule (split i)) := by
  classical
  have h := product_submodules_gt_succ_above (fun p => if p = i then MvPolynomialMatrix.sub_polynomial_matrix_congruence A else c) i
  simpa only [ite_true, i.succAbove_ne, ite_false] using h

theorem inl_ne_zero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) (i : Fin (n + 1)) : ∃ ω, (scalarColumnImage c n i).T ω ≠ 0 := by
  classical
  have h (p : Fin (n + 1)) : ∃ ω x, (if p = i then MvPolynomialMatrix.sub_polynomial_matrix_congruence A else c).T ω x ≠ 0 := by
    by_cases hp : p = i
    · rw [ite_eq_left hp]
      exact value_ne_zero_planar_tensor_families.imp fun _ => Function.ne_iff.1
    · rw [ite_eq_right hp]
      exact hc.imp fun _ => Function.ne_iff.1
  choose ω x hx using h
  exact ⟨ω, Function.ne_iff.2 ⟨fun v => x v.1 v.2, (prod_ne_zero_iff (s := univ)).2 fun p _ => hx p⟩⟩

abbrev row : KroneckerMapTraceEnd :=
  adjoinIdentity l (fun _ : Unit => MvPolynomialMatrix.productSubmodules fun _ : Fin (n + 1) => MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (scalarColumnImage c n) fun _ _ => 1

theorem row_ne_zero [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) : (row c n l).T ≠ 0 := by
  have h₁ : (evalEqZero l (MvPolynomialMatrix.sub_polynomial_matrix_congruence _) (scalarColumnImage c n 0)).T ≠ 0 := value_ne_zero_cut_and_interior_coordinates l (inl_ne_zero c n hc 0)
  have h₂ := ((matrix_in_proof_comap_submodule (MvPolynomialMatrix.product_submodules_gt_comap_submodule fun _ : Fin (n + 1) => A).2 (MvPolynomialMatrix.ZXCondition.refl_impl _)).trans
    (z_x_condition_adjoin_identity (fun _ : Unit => MvPolynomialMatrix.productSubmodules fun _ : Fin (n + 1) => MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (scalarColumnImage c n) () 0)).lam_ne_zero h₁
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₂
  exact Function.ne_iff.2 ⟨z, right_ne_zero_of_mul ((adjoin_identity_eq_inl_exp_identity _ _ _ _ z).symm.trans_ne hz)⟩

abbrev productSubmodulesLab : MvPolynomialMatrix (Fin (n + 1) × (Fin (n + 1) → A)) :=
  ((productSubmodulesScalarColumnImage c n).lab Prod.snd Prod.fst fun o : Option (productSubmodulesScalarColumnImage c n).L => o.elim 0 (productSubmodulesScalarColumnImage c n).d).comapSubmodule
    fun ω => (ω.1, split ω.1 ω.2)

abbrev aevalIdentityScalarColumnImage : KroneckerMapTraceEnd := integral_identity_identity_evaluation_of_tags l (MvPolynomialMatrix.sub_polynomial_matrix_congruence _) (productSubmodulesLab c n) fun β α => aevalIdentitySubmonoid (β = α.2)

open Classical in
theorem z_x_condition_identity [Fintype ι] [Fintype B] (t : MvPolynomialMatrix B) (U : MvPolynomialMatrix (ι × B)) :
    (integral_identity_identity_evaluation_of_tags l (MvPolynomialMatrix.detEqFromCols fun _ : Unit => t) U fun β α => if β.2 = α.2 then 1 else 0).ZXCondition
      (integral_identity_identity_evaluation_of_tags l t U fun β α => aevalIdentitySubmonoid (β = α.2)) := by
  rw [← comap_submodule_identity_mv_polynomial_matrix_shift l (MvPolynomialMatrix.detEqFromCols fun _ : Unit => t) U (Prod.mk ()) id (k' := fun β α => aevalIdentitySubmonoid (β = α.2))
    fun f => Fintype.sum_equiv (Equiv.uniqueProd B Unit).symm _ _ fun _ => rfl]
  exact (shift_uncurry (MvPolynomialMatrix.comap_submodule_loc (fun _ : Unit => t) ()) (MvPolynomialMatrix.Loc.refl_impl U) _).eval_distinct

theorem row_zx_condition : (row c n l).ZXCondition
    ((aevalIdentityScalarColumnImage c n l).up (-(l * Real.log (Fintype.card (Fin (n + 1) → A))))) := by
  have h : (MvPolynomialMatrix.detEqFromCols fun i : Fin (n + 1) => (productSubmodulesScalarColumnImage c n).comapSubmodule (split i)).Loc (productSubmodulesLab c n) :=
    (loc_gt_scalar_column_image (productSubmodulesScalarColumnImage c n)).comap_submodule fun ω : Fin (n + 1) × (Fin (n + 1) → A) => (ω.1, split ω.1 ω.2)
  exact (matrix_comap_submodule (fun _ => (MvPolynomialMatrix.product_submodules_gt_comap_submodule fun _ : Fin (n + 1) => A).1) (scalar_column_image_zx_condition c n) _).trans
    (KroneckerMapTraceEnd.ZXCondition.up ((shift_uncurry (MvPolynomialMatrix.Loc.refl_impl _) h _).eval_distinct.trans (z_x_condition_identity l _ _)) _)

abbrev symRecGt : KroneckerMapTraceEnd := (sym c (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) n l 0).recGt (M := Fin (n + 1)) (symPlanarTensorFamilies c (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) n l 0)
  (fun i => i) (productSubmodulesScalarColumnImage c n).d

theorem aeval_identity_zx_condition : (aevalIdentityScalarColumnImage c n l).ZXCondition (symRecGt c n l) := by
  let ψ (z : ∀ v, (aevalIdentityScalarColumnImage c n l).X v) : ∀ v, (sym c (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) n l 0).X v :=
    Sum.rec (Sum.rec (fun b => Bool.rec (z (.inr (.inr none))) (z (.inl ())) b)
      fun p => z (.inr (.inl (.inr ⟨p.1, p.2⟩)))) fun _ => z (.inr (.inl (.inl ())))
  refine key_prod_ite_zero (fun z => Sum.rec (ψ z) fun v => z (.inr (.inr (some v)))) ?_ (fun z => ?_) fun z _ => ?_
  · rintro ((((_ | _) | p) | v) | v) x₁ x₂ h
    · exact h (.inr (.inr none)) rfl
    · exact h (.inl ()) (zero_add _)
    · exact h (.inr (.inl (.inr ⟨p.1, p.2⟩))) rfl
    · exact h (.inr (.inl (.inl ()))) rfl
    · exact h (.inr (.inr (some v))) rfl
  · let i (o : Option (productSubmodulesScalarColumnImage c n).L) : Fin (n + 1) := z (.inr (.inr o))
    let g (α : Fin (n + 1) × (Fin (n + 1) → A)) : ℚ := (productSubmodulesLab c n).T α fun v => z (.inr v)
    calc _ = ∑ β, ∑ α, aevalIdentitySubmonoid (β = α.2) * aevalIdentitySubmonoid (top (ψ z) = β) * g α :=
          sum_congr rfl fun β _ => sum_congr rfl fun α _ => congrArg (_ * · * _) (aeval_identity_identity_polynomial_endomorphisms ..)
      _ = ∑ j, g (j, top (ψ z)) := by
          rw [sum_comm, Fintype.sum_prod_type]
          simp only [mul_assoc, aeval_identity_identity_symm, aeval_identity_identity_congr_arg]
      _ = g (i none, top (ψ z)) := Fintype.sum_eq_single _ fun j hj =>
          mul_eq_zero_of_left (aeval_identity_eq_zero_submonoid fun h => hj (h none).symm) _
      _ = _ := by
          refine Eq.symm ((aeval_identity_identity_trans _).trans (congrArg₂ (· * ·) (congrArg aevalIdentitySubmonoid (propext ?_)) (sym_eq_top _)))
          exact ⟨fun h o => o.rec rfl h, fun h v => h (some v)⟩
  · refine ((inl_identity_mv_polynomial_matrix_shift ..).trans ((congrArg₂ (· + ·) (value_eq_zero_cut_and_interior_coordinates _) (MvPolynomialMatrix.lab_eq_inl ..)).trans ((zero_add _).trans
      ((MvPolynomialMatrix.inl_identity_mv_polynomial_matrix_loc ..).trans ((congrArg _ (MvPolynomialMatrix.product_submodules_eq_sum ..)).trans (Eq.symm ?_)))))).le
    exact (KroneckerMapTraceEnd.inl_identity_fam_box ..).trans (sym_eq_sum _)

variable {c} in
theorem row_le_sym [Nonempty A] (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.idealMembership ≤ R) :
    (row c n l).zModMaskRightNeZeroOfMul F + l * (n + 1) * Real.log (Fintype.card A) ≤
      (sym c (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) n l 0).zModMaskRightNeZeroOfMul F + Real.pi * R * Real.log (n + 1) := by
  have h0 : 0 ≤ R := c.value_nonneg_planar_tensor_families.trans hR
  have h₁ := ((row_zx_condition c n l).trans ((aeval_identity_zx_condition c n l).up _)).z_mod_bound F (row_ne_zero c n l hc)
  have h₂ := rec_gt_le_z_mod F (M := Fin (n + 1)) (sym c (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) n l 0) (sym_ne_zero n l 0 hc value_ne_zero_planar_tensor_families)
    (symPlanarTensorFamilies c (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) n l 0) (fun i => i) (productSubmodulesScalarColumnImage c n).d h0 (by
      rintro (v | ⟨p, v⟩)
      exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_bound_in_proof_comap_submodule v).trans hR)])
  rw [KroneckerMapTraceEnd.z_mod_identity_exp_mul_refl_trans_gen, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h₁
  rw [Fintype.card_fin, Nat.cast_succ] at h₂
  linarith

end ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
