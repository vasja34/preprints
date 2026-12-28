-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.CutAndInteriorCoordinates

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
open Flat (vleft)

variable (F : Flat) {A : Type} [Fintype A] (c u : MvPolynomialMatrix A) (n : ℕ) (l : ℝ) (q : EuclideanPlane)

def sym : KroneckerMapTraceEnd :=
  { submoduleMatrixSubmodule 0 (recInlUltrafilterRec c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev symPlanarTensorFamilies : (sym c u n l q).V := .inl (.inl false)

section encodeBound
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def comapDistinct : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def mulEqSubring (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def numMemSpan (v : u.L) : u.X v := z (.inr v)

theorem sym_eq_top : (sym c u n l q).T z =
    u.T (top z (comapDistinct z)) (numMemSpan z) * ∏ p, c.T (top z ((comapDistinct z).succAbove p)) (mulEqSubring z p) := by
  refine (inl_identity_cut_and_interior_coordinates 0 _ u z).trans ((sum_congr rfl fun ω _ => ?_).trans ((aeval_identity_identity_congr_arg (top z (comapDistinct z)) fun ω =>
    (∏ p, c.T (top z ((comapDistinct z).succAbove p)) (mulEqSubring z p)) * u.T ω (numMemSpan z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (aeval_identity_identity_trans _)).trans (mul_assoc ..)

theorem sym_eq_sum : (sym c u n l q).supportLeUniv z = u.supportLeUniv (numMemSpan z) + ∑ p, c.supportLeUniv (mulEqSubring z p) := by
  refine (inl_identity_mv_polynomial_matrix_shift 0 (recInlUltrafilterRec c n 0 0) u (fun β α => aevalIdentitySubmonoid (β = α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n * c.finsuppStrictBound) (Fintype.sum_sum_type
    fun v => (recInlUltrafilterRec c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁ : ∑ b : Bool, (recInlUltrafilterRec c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂ : ∑ p : Fin n × c.L, (recInlUltrafilterRec c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (mulEqSubring z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [MvPolynomialMatrix.supportLeUniv, sum_add_distrib]
end encodeBound

variable {c u} in
theorem sym_ne_zero (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', hScIdentitySelfSumOfIsEmpty⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hScIdentitySelfSumOfIsEmpty
  let z : ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0 : Fin (n + 1)) (Fin.cons ω' fun _ => ω : Fin (n + 1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (sym_eq_top z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩

theorem rec_inl_eq_sym_sym (δ h : ℝ) : submoduleMatrixSubmodule δ (recInlUltrafilterRec c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine eq_update_iff_eq (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (add_identity_cut_and_interior_coordinates h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl

theorem rec_inl_eq_sym (δ h : ℝ) :
    (submoduleMatrixSubmodule 0 (recInlUltrafilterRec c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  have h0 (p : EuclideanPlane) : p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [mul_eq_zero_statement_eq_proof_type, add_zero]
  refine eq_update_iff_eq (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((add_identity_cut_and_interior_coordinates h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl

variable {c u} in
theorem sym_bound (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : EuclideanPlane) :
    (sym c u n l q').zModMaskRightNeZeroOfMul F ≤ (sym c u n l q).zModMaskRightNeZeroOfMul F + dist q q' * Real.log (n + 1) := by
  have h := z_mod_bound_cut_and_interior_coordinates F (sym c u n l q) (sym_ne_zero n l q hc hu) (symPlanarTensorFamilies c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) hvImpl
    exacts [absurd rfl hvImpl, rfl, rfl, rfl])
  have e : Fintype.card ((sym c u n l q).X (symPlanarTensorFamilies c u n l q)) = n + 1 := Fintype.card_fin (n + 1)
  rw [e, Nat.cast_succ] at h
  exact h

theorem sym_zx_condition : (sym c u n l !₂[0, l]).ZXCondition ((submoduleMatrixSubmodule l (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).mul (cutAndInteriorCoordinates l c n)) := by
  refine key_prod_ite_zero (fun z => Sum.rec (cutOutInWeightGt l u (top z (comapDistinct z)) (numMemSpan z))
    (cutAndInteriorCoordinatesPlanarTensorFamilies l c (fun p => top z ((comapDistinct z).succAbove p)) (mulEqSubring z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂ : ∀ v, (sym c u n l !₂[0, l]).X v)
        (h : ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v) : top x₁ = top x₂ ∧ comapDistinct x₁ = comapDistinct x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr($((hloc x₁ x₂ h).1) $((hloc x₁ x₂ h).2))
    · exact h (.inr v) rfl
    · exact congr($((hloc x₁ x₂ h).1) (Fin.succAbove $((hloc x₁ x₂ h).2) p))
    · exact h (.inl (.inr (p, v))) rfl
  · exact (sym_eq_top z).trans (congrArg₂ (· * ·) (inl_identity_sum_congr_eq l u ..) (cut_and_interior_coordinates_eq_prod l c n ..)).symm
  · exact ((sym_eq_sum z).trans
      ((IteNeRightIffFlatTheory.inl_identity_mv_polynomial_matrix_loc ..).trans (congrArg₂ (· + ·) (inl_identity_zero_add_eq l u ..) (cut_and_interior_coordinates_eq_sum l c n ..))).symm).le

variable {c u} in
theorem sym_le_z_mod (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).zModMaskRightNeZeroOfMul F ≤
    (submoduleMatrixSubmodule l (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) u).zModMaskRightNeZeroOfMul F + n * (submoduleMatrixSubmodule l (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) c).zModMaskRightNeZeroOfMul F := by
  have h := (sym_zx_condition c u n l).z_mod_bound F (sym_ne_zero n l _ hc hu)
  rwa [KroneckerMapTraceEnd.submatrix_identity_product_submodules F (value_ne_zero_cut_and_interior_coordinates l hu) (cut_and_interior_coordinates_ne_zero l n hc), cut_and_interior_coordinates_eq_z_mod F l n hc] at h

abbrev symRecGtSym : KroneckerMapTraceEnd := (sym c c n l 0).recGt (M := Fin (n + 1)) (symPlanarTensorFamilies c c n l 0) (fun i => i) c.d

abbrev cardLeMul : KroneckerMapTraceEnd := KroneckerMapTraceEnd.mvPolynomialIdentity (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem z_x_condition_cut_and_interior : (symRecGtSym c n l).ZXCondition ((cardLeMul c n).mul (cutAndInteriorCoordinates l c (n + 1))) := by
  let s (z : ∀ v, (symRecGtSym c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z : ∀ v, (symRecGtSym c n l).X v) (v : c.L) : Fin (n + 1) := z (.inr v)
  let w (z : ∀ v, (symRecGtSym c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (numMemSpan (s z) v) (fun p => mulEqSubring (s z) p v) j
  have hw (z) (h : ∀ v, i z v = comapDistinct (s z)) :
      w z (comapDistinct (s z)) = numMemSpan (s z) ∧ ∀ p, w z ((comapDistinct (s z)).succAbove p) = mulEqSubring (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z) : (symRecGtSym c n l).T z = aevalIdentitySubmonoid (∀ v, i z v = comapDistinct (s z)) * (sym c c n l 0).T (s z) := aeval_identity_identity_trans _
  refine key_prod_ite_zero (fun z => Sum.rec (Option.rec (comapDistinct (s z)) (i z)) (cutAndInteriorCoordinatesPlanarTensorFamilies l c (top (s z)) (w z)))
    ?_ (fun z => ?_) fun z hz => ?_
  · rintro ((_ | v) | ⟨j, _ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have h₁ : i x₁ v = i x₂ v := h (.inr v) rfl
      have h₂ : numMemSpan (s x₁) v = numMemSpan (s x₂) v := h (.inl (.inr v)) rfl
      have h₃ (p) : mulEqSubring (s x₁) p v = mulEqSubring (s x₂) p v := h (.inl (.inl (.inr (p, v)))) rfl
      change w x₁ j v = w x₂ j v
      simp only [w, h₁, h₂, h₃]
  · have hU : (cardLeMul c n).T (Option.rec (comapDistinct (s z)) (i z)) = aevalIdentitySubmonoid (∀ v, i z v = comapDistinct (s z)) := by
      refine (aeval_identity_identity_trans 1).trans ((mul_one _).trans (congrArg aevalIdentitySubmonoid (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (cut_and_interior_coordinates_eq_prod l c (n + 1) ..)).trans ?_))
    by_cases h : ∀ v, i z v = comapDistinct (s z)
    · rw [sym_eq_top, Fin.prod_univ_succAbove _ (comapDistinct (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [aeval_identity_eq_zero_submonoid h, zero_mul, zero_mul]
  · have h : ∀ v, i z v = comapDistinct (s z) := aeval_identity_iff_p.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x) : (cardLeMul c n).supportLeUniv x = 0 := (add_zero _).trans sum_const_zero
    refine (KroneckerMapTraceEnd.inl_identity_fam_box _ _ _ _ z).trans_le (ge_of_eq
      ((IteNeRightIffFlatTheory.inl_identity_mv_polynomial_matrix_loc ..).trans ((congrArg₂ (· + ·) (hU _) (cut_and_interior_coordinates_eq_sum l c (n + 1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (comapDistinct (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (sym_eq_sum (s z)).symm

variable {c} in
theorem sym_le_z_mod_sym (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.idealMembership ≤ R) : (sym c c n l 0).zModMaskRightNeZeroOfMul F ≤
    (n + 1) * (submoduleMatrixSubmodule l (MvPolynomialMatrix.sub_polynomial_matrix_congruence A) c).zModMaskRightNeZeroOfMul F + Real.pi * R * Real.log (n + 1) := by
  have h := ((KroneckerMapTraceEnd.eval_distinct_exp_mul_refl_trans_gen ..).trans (z_x_condition_cut_and_interior c n l)).z_mod_bound F (sym_ne_zero n l 0 hc hc)
  have h0 : 0 ≤ R := c.value_nonneg_planar_tensor_families.trans hR
  have hU : (cardLeMul c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)),
    ((aeval_identity_identity_trans 1).trans (mul_one _)).trans_ne (aeval_identity_iff_p.2 fun _ _ => rfl)⟩
  have hV : vleft (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (vleft_bound_exists_flat _ (fun _ => 0) h0 ?_).trans_eq (by rw [vleft_eq_zero, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_bound_in_proof_comap_submodule v).trans hR)]
  rw [KroneckerMapTraceEnd.submatrix_identity_product_submodules F hU (cut_and_interior_coordinates_ne_zero l _ hc), cut_and_interior_coordinates_eq_z_mod F l _ hc, KroneckerMapTraceEnd.z_mod_eq_vleft, Fintype.card_fin, Nat.cast_succ] at h
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]

variable {c} in
theorem sym_bound_sym (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.evalIff s) n l !₂[0, t * l]).zModMaskRightNeZeroOfMul F ≤
      s * (sym c c n l 0).zModMaskRightNeZeroOfMul F + t * (sym c (c.evalIff 0) n l !₂[0, l]).zModMaskRightNeZeroOfMul F := by
  let b := sym c (c.evalIff 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (KroneckerMapTraceEnd.zModMaskRightNeZeroOfMul F) (eq_update_iff_eq (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (z_mod_bound_planar_tensor_families F (sym c c n l 0) (sym_ne_zero n l 0 hc hc) _ b.y _ b.wt _ b.finsuppStrictBound hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t * l] = s • (0 : EuclideanPlane) + t • !₂[0, l]
      rw [smul_zero, zero_add, mul_identity_cut_and_interior_coordinates]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · change n * c.finsuppStrictBound + s * c.finsuppStrictBound = s * (n * c.finsuppStrictBound + c.finsuppStrictBound) + t * (n * c.finsuppStrictBound + 0 * c.finsuppStrictBound)
    linear_combination -(n * c.finsuppStrictBound) * hst

end ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
