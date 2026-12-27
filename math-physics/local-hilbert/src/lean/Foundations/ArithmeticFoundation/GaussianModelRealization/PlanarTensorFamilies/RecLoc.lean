-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialMatrixShift

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (vleft)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q] [DecidableEq Q]
  [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem KroneckerMapTraceEnd.rec_gt_le_exp (a : KroneckerMapTraceEnd) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.recGt v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · rw [KroneckerMapTraceEnd.value_eq_zero_mv_polynomial_matrix_shift F G (funext fun z => hM.elim (c (z (Sum.inl v₀))))]
    exact mul_nonneg (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F G a) (Real.exp_pos _).le
  have h := KroneckerMapTraceEnd.exp_bound_decidable_eq F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => m₀) v₀ c)
    (fun x _ u hu v hvImpl => by rw [mem_singleton.1 hu, mem_singleton.1 hvImpl]) (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  have h₁ : vleft (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) ≤ Real.pi * R := by
    refine (vleft_bound_exists_flat _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [vleft_eq_zero, zero_add])
    rintro (⟨v, hvImpl⟩ | p)
    · simpa [mem_singleton.1 hvImpl] using hR
    · exact hq p
  have h₂ := vleft_nonneg fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F G a
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

def MvPolynomialMatrix.lab (e : MvPolynomialMatrix A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) : MvPolynomialMatrix C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  hFinitePlaceIdentity := Sum.rec e.hFinitePlaceIdentity fun _ => inferInstance
  T γ z := aevalIdentitySubmonoid (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  finsuppStrictBound := e.finsuppStrictBound

omit [Fintype A] [Fintype C] in
theorem MvPolynomialMatrix.lab_eq_inl (e : MvPolynomialMatrix A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) (z) :
    (e.lab π c q).supportLeUniv z = e.supportLeUniv fun l => z (.inl l) := by
  refine congrArg (· + e.finsuppStrictBound) ((Fintype.sum_sum_type fun l => (e.lab π c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

theorem KroneckerMapTraceEnd.inl_identity_fam_box (a : KroneckerMapTraceEnd) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (z) :
    (a.recGt v₀ c q).supportLeUniv z = a.supportLeUniv fun v => z (.inl v) := by
  refine congrArg (· + a.finsuppStrictBound) ((Fintype.sum_sum_type fun l => (a.recGt v₀ c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

omit [Fintype A] in
private theorem lab_gt_rec_gt (s : ℝ) (t : MvPolynomialMatrix B) (e : MvPolynomialMatrix A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) : (integral_identity_identity_evaluation_of_tags s t (e.lab π c q) k).ZXCondition
      ((integral_identity_identity_evaluation_of_tags s t (e.lab π c fun _ : Unit => 0) k).recGt (M := M) (.inr (.inr ())) (fun x => x) q) := by
  refine KroneckerMapTraceEnd.ZXCondition.loc_comap_submodule (Sum.elim (Sum.map id (Sum.map id fun _ => q₀)) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
    (fun | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id)
    (fun z => ?_) fun z _ => ?_
  · rintro ((l | l | l) | p)
    exacts [rfl, rfl, h₀.symm, rfl]
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((aeval_identity_identity_trans _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
      (sum_congr rfl fun γ _ => (mul_left_comm ..).trans (congrArg _ ((mul_assoc ..).symm.trans ?_))))))
    refine congrArg (· * _) ((aeval_identity_identity_planar_tensor_families _ _).symm.trans (congrArg aevalIdentitySubmonoid (propext ?_)))
    exact ⟨fun h p => (h.1 p).trans (h.2 ()), fun h => ⟨fun p => (h p).trans (h q₀).symm, fun _ => h q₀⟩⟩
  · refine ((inl_identity_mv_polynomial_matrix_shift ..).trans (Eq.symm ((KroneckerMapTraceEnd.inl_identity_fam_box ..).trans ((inl_identity_mv_polynomial_matrix_shift ..).trans ?_)))).le
    exact congrArg₂ (· + ·) rfl ((MvPolynomialMatrix.lab_eq_inl ..).trans (MvPolynomialMatrix.lab_eq_inl e π c q fun l => z (.inr l)).symm)

omit [Fintype A] in
theorem lab_bound_rec_loc (s : ℝ) (t : MvPolynomialMatrix B) (e : MvPolynomialMatrix A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) {q₀ : Q} (h₀ : q q₀ = 0)
    (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) : (integral_identity_identity_evaluation_of_tags s t (e.lab π c q) k).ex F G ≤
      (integral_identity_identity_evaluation_of_tags s t (e.lab π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((lab_gt_rec_gt s t e π c q h₀ k).sum_le_card F hG).trans
    (KroneckerMapTraceEnd.rec_gt_le_exp F (M := M) (integral_identity_identity_evaluation_of_tags s t (e.lab π c fun _ : Unit => 0) k) (.inr (.inr ())) (fun x => x) q hR
      (fun p => (dist_zero_right _).trans_le (hq p)) hG)

omit [Fintype A] in
open Classical in
theorem MvPolynomialMatrix.loc_gt_rec_loc (a : ι → MvPolynomialMatrix A) (f : P → ι) :
    (detEqFromCols fun p => a (f p)).Loc ((detEqFromCols a).lab (Prod.map f id) Prod.fst (detEqFromCols a).d) := by
  let n (p : P) (y : ∀ l, (a (f p)).X l) : ∀ l, ((detEqFromCols a).lab (Prod.map f id) Prod.fst (detEqFromCols a).d).X l :=
    Sum.rec (supIdentity a (f p) y) fun _ => p
  let φ (x : ∀ l, ((detEqFromCols a).lab (Prod.map f id) Prod.fst (detEqFromCols a).d).X l) : ∀ o, (detEqFromCols fun p => a (f p)).X o :=
    Option.rec (x (.inr none)) fun q =>
      if x (.inr (some ⟨f q.1, q.2⟩)) = q.1 then x (.inl (some ⟨f q.1, q.2⟩)) else none
  have hφ (p y) : φ (n p y) = supIdentity (fun p => a (f p)) p y := (iff_sup_identity _).2
    ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (sup_identity_identity_trans y l)⟩
  refine Loc.loc_in_proof_mv_polynomial_matrix (fun ω => n ω.1) (fun ω => (a (f ω.1)).T ω.2) (fun ω x => ?_)
    (aeval_identity_mem_submonoid (detEqFromCols fun p => a (f p)).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, sup_identity_identity_mv_polynomial_matrix]) fun ω x y _ h => ?_
  · refine (congrArg _ (sup_identity_identity_mv_polynomial_matrix ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((aeval_identity_identity_planar_tensor_families _ _).symm.trans (congrArg aevalIdentitySubmonoid (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | q
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (p : P) (c : Option _) => if p = q.1 then c else none)
          (h' (.inr (some ⟨f q.1, q.2⟩)) rfl) (h' (.inl (some ⟨f q.1, q.2⟩)) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (aeval_identity_iff_p.1 h).trans (hφ _ _)
    exact ((sup_identity_identity_det_eq_from_cols (a := fun p => a (f p)) y).trans ((lab_eq_inl ..).trans (sup_identity_identity_det_eq_from_cols y)).symm).le

omit [Fintype B] in
theorem MvPolynomialMatrix.lab_gt_loc (a : ι → MvPolynomialMatrix A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((detEqFromCols a).lab (Prod.map f id) Prod.fst fun _ : Unit => 0).natDegreeNeEval fun β α => c α.1 * k β (Prod.map f id α)).Loc
      ((detEqFromCols a).natDegreeNeEval k) := by
  refine Loc.loc_in_proof_mv_polynomial_matrix_loc (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * aevalIdentitySubmonoid (x (.inl none) = f (x (.inr ()))))
    (ProdCoeSortCondition.z_mod_iff (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, h (.inl none) rfl]) (fun β x => ?_)
    fun _ x _ => (lab_eq_inl (detEqFromCols a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  refine Eq.trans ?_ (congrArg _ (sum_identity_sup_identity a (k β) _).symm)
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single (α := P) (x (.inr ())) fun p hp => ?_).trans ?_)
  · exact sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left (aeval_identity_eq_zero_submonoid fun h => hp (h ()).symm) _)
  refine (sum_congr rfl fun ω _ => ?_).trans (mul_sum ..).symm
  refine (congrArg _ ((congrArg (· * _) (aeval_identity_eq_one fun _ => rfl)).trans (one_mul _))).trans ?_
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [aeval_identity_eq_one h, mul_one, mul_assoc, h]
    rfl
  · rw [aeval_identity_eq_zero_submonoid h, mul_zero, zero_mul]
    exact mul_eq_zero_of_right _ (value_eq_zero_sup_identity h)

theorem mul_le_exp_rec_loc (s : ℝ) (t : MvPolynomialMatrix B) (a : ι → MvPolynomialMatrix A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (integral_identity_identity_evaluation_of_tags s t (MvPolynomialMatrix.detEqFromCols fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (integral_identity_identity_evaluation_of_tags s t (MvPolynomialMatrix.detEqFromCols a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  refine ((shift_uncurry (MvPolynomialMatrix.Loc.refl_impl t) (MvPolynomialMatrix.loc_gt_rec_loc a f) _).eval_distinct.sum_le_card F hG).trans
    ((lab_bound_rec_loc F s t _ _ _ (MvPolynomialMatrix.detEqFromCols a).d (q₀ := none) rfl _ hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((shift_uncurry_loc t (MvPolynomialMatrix.lab_gt_loc a f c k)).eval_distinct.sum_le_card F hG) (Real.exp_pos _).le))
  rintro (_ | ⟨i, l⟩)
  · exact norm_zero.trans_le hR
  · exact ha i l

theorem sum_le_exp_rec_loc (s : ℝ) (t : MvPolynomialMatrix B) (a : ι → MvPolynomialMatrix A) (a' : ι' → MvPolynomialMatrix A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').ZXCondition (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R)
    (hG : 0 < G) : (integral_identity_identity_evaluation_of_tags s t (MvPolynomialMatrix.detEqFromCols a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (integral_identity_identity_evaluation_of_tags s t (MvPolynomialMatrix.detEqFromCols a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  let k' : B → P × A → ℚ := fun β α => q α.1.1.1 α.1.1.2 * k β (α.1.1.1, α.2)
  have e : (integral_identity_identity_evaluation_of_tags s t (MvPolynomialMatrix.detEqFromCols a') fun β α => ∑ i, k β (i, α.2) * q i α.1) =
      integral_identity_identity_evaluation_of_tags s t ((MvPolynomialMatrix.detEqFromCols a').comapSubmodule (Prod.map (fun p : P => p.1.2) id)) k' := by
    refine (comap_submodule_identity_mv_polynomial_matrix_shift s t (MvPolynomialMatrix.detEqFromCols a') id _ fun f => sum_congr rfl fun β _ => ?_).symm
    have hP (g : ι × ι' → ℚ) : ∑ p : P, q p.1.1 p.1.2 * g p.1 = ∑ p : ι × ι', q p.1 p.2 * g p := by
      rw [← sum_subtype (univ.filter fun p : ι × ι' => q p.1 p.2 ≠ 0) (by simp) fun p => q p.1 p.2 * g p]
      exact sum_filter_of_ne fun _ _ => left_ne_zero_of_mul
    calc _ = ∑ p : P, q p.1.1 p.1.2 * ∑ ω, k β (p.1.1, ω) * f β (p.1.2, ω) := by
          simp only [Fintype.sum_prod_type, mul_sum, k', mul_assoc, Prod.map, id]
      _ = _ := by
          rw [hP fun p => ∑ ω, k β (p.1, ω) * f β (p.2, ω), Fintype.sum_prod_type_right, Fintype.sum_prod_type]
          refine sum_congr rfl fun i' _ => ?_
          simp only [mul_sum, sum_mul]
          exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have h₁ := (shift_uncurry (s := s) (MvPolynomialMatrix.Loc.refl_impl t) (MvPolynomialMatrix.comap_submodule_gt a' fun p : P => p.1.2) k').eval_distinct
  have h₂ := z_x_condition_mv_polynomial_matrix_shift (s := s) (Relation.ReflTransGen.refl (a := t)) (MvPolynomialMatrix.relation_refl_trans_gen fun p : P => h _ _ p.2) k'
  have h₃ := mul_le_exp_rec_loc F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
  have h₄ : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 (Fintype.card_subtype_le _))
  have h₅ := KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F G (integral_identity_identity_evaluation_of_tags s t (MvPolynomialMatrix.detEqFromCols a) k)
  rw [e]
  refine ((h₁.trans h₂).sum_le_card F hG).trans (h₃.trans ?_)
  gcongr

end ArithmeticProofFramework.FlatRealization
