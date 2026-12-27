-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodulesComapSubmodule
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.PolynomialEndomorphisms

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
open MvPolynomialMatrix
open Flat (vleft)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

theorem z_mod_bound_prod_const_one_empty (a : KroneckerMapTraceEnd) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → KroneckerMapTraceEnd) (hY : ∀ m, (Y m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.recInlKroneckerTrace v₀ c Y).ex F G ≤
      (a.recPlanarTensorFamilies v₀ fun x => (Y (c x)).zModMaskRightNeZeroOfMul F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  classical
  have h := KroneckerMapTraceEnd.z_mod_bound_kronecker_map_trace_end F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun x _ u hu v hvImpl => by rw [mem_singleton.1 hu, mem_singleton.1 hvImpl]) (mem_singleton_self v₀) Y hY hG
  rw [Function.update_self] at h
  have h₁ : vleft (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) ≤
      Real.pi * R := by
    refine (vleft_bound_exists_flat _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [vleft_eq_zero, zero_add])
    rintro (⟨v, hvImpl⟩ | p)
    · simpa [mem_singleton.1 hvImpl] using hR
    · exact hq p.1 p.2
  have h₂ := vleft_nonneg fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F G (a.recPlanarTensorFamilies v₀ fun x => (Y (c x)).zModMaskRightNeZeroOfMul F)
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

open Classical in
def hidImpl (Y : M → KroneckerMapTraceEnd) : MvPolynomialMatrix M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := KroneckerMapTraceEnd.recInProof (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  finsuppStrictBound := 0

def supIdentityProdConstOneEmpty (Y : M → KroneckerMapTraceEnd) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (hidImpl Y).X p :=
  fun p => supIdentity (fun m => endPolynomialEndomorphisms (Y m)) m y (some p)

theorem aeval_identity_identity_prod_const_one_empty (Y : M → KroneckerMapTraceEnd) (m : M) (z) : (hidImpl Y).T m z = ∑ y, aevalIdentitySubmonoid (z = supIdentityProdConstOneEmpty Y m y) * (Y m).T y := by
  have h := sup_identity_identity_mv_polynomial_matrix (fun m => endPolynomialEndomorphisms (Y m)) (m, ()) fun | none => m | some p => z p
  refine (Eq.symm (h.symm.trans (ite_eq_left rfl))).trans ?_
  refine sum_congr rfl fun y _ => congrArg (aevalIdentitySubmonoid · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  exact funext fun o => by cases o <;> rfl

theorem sup_identity_identity_prod_const_one_empty (Y : M → KroneckerMapTraceEnd) (m : M) (y) : (Y m).finsuppStrictBound + (hidImpl Y).supportLeUniv (supIdentityProdConstOneEmpty Y m y) = (Y m).supportLeUniv y := by
  refine Eq.trans ?_ (sup_identity_identity_det_eq_from_cols (a := fun m => endPolynomialEndomorphisms (Y m)) y)
  refine (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) (Eq.symm ?_))
  exact Fintype.sum_option fun o => (detEqFromCols fun m => endPolynomialEndomorphisms (Y m)).wt o (supIdentity _ m y o)

theorem add_identity_planar_tensor_families (a : ι → MvPolynomialMatrix A) (g : ι → ℝ) (z) :
    (detEqFromCols fun i => (a i).up (g i)).supportLeUniv z = (detEqFromCols a).supportLeUniv z + g (z none) := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (detEqFromCols fun i => (a i).up (g i)).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + g (z none)) ((add_zero _).trans (Fintype.sum_option fun o => (detEqFromCols a).wt o (z o)))).trans ?_
  exact add_right_comm ..

variable (a : ι → MvPolynomialMatrix A) (c : ι → M) (Y : M → KroneckerMapTraceEnd)

def comapIdentityProdConstOneEmpty : MvPolynomialMatrix (ι × A) := ((detEqFromCols fun i => (a i).up (Y (c i)).finsuppStrictBound).mul (hidImpl Y)).comapSubmodule fun ω => (ω, c ω.1)

theorem comap_submodule_gt_prod_const_one_empty (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (detEqFromCols fun i => comapSubmodulePolynomialEndomorphisms (a i) (Y (c i))).Loc (comapIdentityProdConstOneEmpty a c Y) := by
  refine loc_in_proof_product_submodules_comap_submodule (e := comapIdentityProdConstOneEmpty a c Y)
    (fun i y => Sum.rec (supIdentity a i fun l => y (.inl l)) (supIdentityProdConstOneEmpty Y (c i) fun v => y (.inr v))) (fun ω x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i, l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (iff_sup_identity _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (sup_identity_identity_mv_polynomial_matrix a ω fun l => x (.inl l)) (aeval_identity_identity_prod_const_one_empty Y (c ω.1) fun l => x (.inr l))).trans
      ((inl_eq_sum (X := (comapSubmodulePolynomialEndomorphisms (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((aeval_identity_identity_planar_tensor_families ..).symm.trans (congrArg aevalIdentitySubmonoid (propext ?_))))
    refine ⟨fun h => funext ?_, ?_⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine Eq.ge ((inl_identity_mv_polynomial_matrix_loc (detEqFromCols fun i => (a i).up (Y (c i)).finsuppStrictBound) (hidImpl Y) _).trans ?_)
    refine (congrArg (· + _) (add_identity_planar_tensor_families a (fun i => (Y (c i)).finsuppStrictBound) (supIdentity a i fun l => y (.inl l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (sup_identity_identity_det_eq_from_cols _) (sup_identity_identity_prod_const_one_empty ..)).trans (comap_submodule_eq_inl ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [sup_identity_eq_none _ hj l, sup_identity_eq_none (a := fun m => endPolynomialEndomorphisms (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [sup_identity_identity_trans _ l, sup_identity_identity_trans (a := fun m => endPolynomialEndomorphisms (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem comap_identity_zx_condition (t : MvPolynomialMatrix B) (k : B → ι × A → ℚ) :
    (integral_identity_identity_evaluation_of_tags s t (comapIdentityProdConstOneEmpty a c Y) k).ZXCondition ((integral_identity_identity_evaluation_of_tags s t (detEqFromCols a) k).recInlKroneckerTrace (.inr none) c Y) := by
  refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (hidImpl Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := value_eq_zero_sup_identity (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine ((inl_identity_mv_polynomial_matrix_shift ..).trans (Eq.symm ((IteNeRightIffFlatTheory.inl_identity_triv ..).trans ((congrArg (· + _) (inl_identity_mv_polynomial_matrix_shift ..)).trans ?_)))).le
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((inl_identity_mv_polynomial_matrix_loc _ (hidImpl Y) _).trans ?_)))
    refine (congrArg (· + _) (add_identity_planar_tensor_families a (fun i => (Y (c i)).finsuppStrictBound) _)).trans ((add_assoc ..).trans ?_)
    exact congrArg _ (congrArg _ (add_zero _))

theorem comap_submodule_le_z_mod [Nonempty M] (t : MvPolynomialMatrix B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (integral_identity_identity_evaluation_of_tags s t (detEqFromCols fun i => comapSubmodulePolynomialEndomorphisms (a i) (Y (c i))) k).ex F G ≤
      (integral_identity_identity_evaluation_of_tags s t (detEqFromCols fun i => (a i).up ((Y (c i)).zModMaskRightNeZeroOfMul F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  refine (((shift_uncurry (Loc.refl_impl t) (comap_submodule_gt_prod_const_one_empty a c Y hc) k).eval_distinct.trans (comap_identity_zx_condition a c Y t k)).sum_le_card F hG).trans
    ((z_mod_bound_prod_const_one_empty F (integral_identity_identity_evaluation_of_tags s t (detEqFromCols a) k) (.inr none) c Y hY hR
      (fun m v => (dist_zero_right _).trans_le (hq m v)) hG).trans
      (mul_le_mul_of_nonneg_right (KroneckerMapTraceEnd.ZXCondition.sum_le_card F ?_ hG) (Real.exp_pos _).le))
  refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ => ?_
  · rw [prod_const_one, one_mul]
    rfl
  · refine ((IteNeRightIffFlatTheory.add_identity_triv ..).trans ((congrArg (· + _) (inl_identity_mv_polynomial_matrix_shift ..)).trans ((add_assoc ..).trans ?_))).le
    exact Eq.symm ((inl_identity_mv_polynomial_matrix_shift ..).trans (congrArg _ (add_identity_planar_tensor_families a (fun i => (Y (c i)).zModMaskRightNeZeroOfMul F) _)))

private def ackMembership : KroneckerMapTraceEnd := { KroneckerMapTraceEnd.mvPolynomialIdentity Unit (Empty.elim : Empty → EuclideanPlane) with T := fun _ => 1 }

private theorem z_x_condition_comap_submodule (e : MvPolynomialMatrix A) : e.ZXCondition (comapSubmodulePolynomialEndomorphisms e ackMembership) := by
  refine ZXCondition.loc_comap_submodule (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((comap_submodule_eq_inl ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans (add_zero _)))

omit [Fintype A] in
private theorem add_identity_prod_const_one_empty (e : MvPolynomialMatrix A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with finsuppStrictBound := w }) (add_assoc ..)

theorem adjoin_identity_bound_prod_const_one_empty {r r' : MvPolynomialMatrix A} {Y : KroneckerMapTraceEnd} (h : r'.ZXCondition (comapSubmodulePolynomialEndomorphisms r Y)) (hY : Y.T ≠ 0) (hR : 0 ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → MvPolynomialMatrix A) (a : ι → MvPolynomialMatrix A) (m : Matrix (Option κ) ι ℚ) :
    (adjoinIdentity s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (adjoinIdentity s (fun o => o.elim (r.up (w + Y.zModMaskRightNeZeroOfMul F)) b) a m).ex F G * Real.exp (Real.pi * R * Real.log 2 / G) := by
  have h1 : ackMembership.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : ackMembership.zModMaskRightNeZeroOfMul F = 0 := IteNeRightIffFlatTheory.subsingleton_elim_eq F ⟨Empty.elim⟩ h1
  have key := comap_submodule_le_z_mod F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ ackMembership Y) (detEqFromCols a) (fun α β => aevalIdentitySubmonoid (β.2 = α.2) * m β.1 α.1) ?_ ?_ hR ?_ hG
  · rw [← add_zero_fin_cases_gt, ← add_zero_fin_cases_gt, Fintype.card_bool, Nat.cast_ofNat] at key
    rw [adjoin_identity_eq_aeval_identity, adjoin_identity_eq_aeval_identity, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, KroneckerMapTraceEnd.exp_identity_eval_eq_zero, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((z_x_condition_mv_polynomial_matrix_shift (relation_refl_trans_gen ?_) (ZXCondition.refl_impl _) _).sum_le_card F hG).trans (key.trans
      (mul_le_mul_of_nonneg_right ((z_x_condition_mv_polynomial_matrix_shift (relation_refl_trans_gen ?_) (ZXCondition.refl_impl _) _).sum_le_card F hG) (Real.exp_pos _).le)))
      (Real.exp_pos _).le
    · rintro (_ | k)
      exacts [comap_submodule_identity_polynomial_endomorphisms r Y w ▸ h.up le_rfl, z_x_condition_comap_submodule _]
    · rintro (_ | k)
      · exact add_identity_prod_const_one_empty r w _ ▸ ZXCondition.refl_impl _
      · simpa [MvPolynomialMatrix.up, h2] using ZXCondition.refl_impl (b k)
  · rintro (_ | i) (_ | j) v hvImpl
    exacts [rfl, v.elim, absurd hvImpl Bool.false_ne_true, v.elim]
  · rintro (_ | _)
    exacts [hY, h1]
  · rintro (_ | _) v
    exacts [hq v, v.elim]

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
