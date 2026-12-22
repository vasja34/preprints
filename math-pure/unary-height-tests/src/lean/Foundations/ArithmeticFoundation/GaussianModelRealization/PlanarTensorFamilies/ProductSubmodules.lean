-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.CardBound
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open KroneckerMapTraceEnd
open Flat (vleft)
variable (F : Flat) {a b : KroneckerMapTraceEnd}

theorem vleft_identity {V : Type} [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) : F.g y = vleft y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [TensorValuation.g, F.const _ _ fun u => hV.elim u, zero_div, ← vleft_eq_zero (V := V) 0]
    exact congrArg vleft (Subsingleton.elim ..)
  · exact F.vleft_identity y

theorem subsingleton_elim_eq (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.zModMaskRightNeZeroOfMul F = a.finsuppStrictBound := by
  rw [zModMaskRightNeZeroOfMul, show a.wt = 0 from Subsingleton.elim .., GNonnegMonoGNonnegData.s_sup_identity_polynomial_g_nonneg _ ha, polynomial_g_nonneg_eq_polynomial,
    F.const _ _ fun u => hV.elim u, zero_add]

theorem value_ne_zero_product_submodules (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec x x', _root_.mul_ne_zero hx hx'⟩

theorem submatrix_identity_product_submodules (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).zModMaskRightNeZeroOfMul F = a.zModMaskRightNeZeroOfMul F + b.zModMaskRightNeZeroOfMul F := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x₁, -⟩ := Function.ne_iff.1 hb
  let y : a.V ⊕ b.V → EuclideanPlane := Sum.elim a.y b.y
  have h1 := s_sup_identity_s_sup_identity_planar_tensor_families F.toTensorValuation y (push_ne_zero ha Sum.inl) (push_ne_zero hb Sum.inr)
    (fun o α => ∑ v with Sum.inl v = o, a.wt v (α v)) fun o β => ∑ v with Sum.inr v = o, b.wt v (β v)
  rw [s_sup_identity_decidable_eq _ _ ha, s_sup_identity_decidable_eq _ _ hb] at h1
  let : ∀ v : a.V ⊕ b.V, Fintype ((a.mul b).X v) := (a.mul b).hFinitePlaceIdentity
  have h2 : (polynomialGNonneg F.toTensorValuation y).sSupGNonnegSSup (X := (a.mul b).X) (a.mul b).T (a.mul b).wt =
      (polynomialGNonneg F.toTensorValuation a.y).sSupGNonnegSSup a.T a.wt + (polynomialGNonneg F.toTensorValuation b.y).sSupGNonnegSSup b.T b.wt := by
    refine Eq.trans (le_antisymm ?_ ?_) h1
    · refine (polynomialGNonneg F.toTensorValuation y).s_sup_bound_to_tensor_valuation (X := (a.mul b).X) (Y := fun _ => (∀ v, a.X v) × ∀ v, b.X v)
        (Sum.rec (fun v x => (Function.update x₀ v x, x₁)) fun v x => (x₀, Function.update x₁ v x))
        (fun z => congrArg₂ (· * ·) (congrArg a.T (funext fun _ => (Function.update_self ..).symm))
          (congrArg b.T (funext fun _ => (Function.update_self ..).symm))) (value_ne_zero_product_submodules ha hb) ?_
      rintro (v | v) x
      · simp only [Sum.inl.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, add_zero]
        exact (congrArg (a.wt v) (Function.update_self ..)).ge
      · simp only [Sum.inr.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, zero_add]
        exact (congrArg (b.wt v) (Function.update_self ..)).ge
    · refine (polynomialGNonneg F.toTensorValuation y).s_sup_bound_to_tensor_valuation (X := fun _ => (∀ v, a.X v) × ∀ v, b.X v) (Y := (a.mul b).X)
        (Sum.rec (fun v x => x.1 v) fun v x => x.2 v) (fun z => by rfl)
        (value_ne_zero_of_isomorphic (push_ne_zero ha _) (push_ne_zero hb _)) ?_
      rintro (v | v) x <;> simp [mul, filter_eq']
  change (polynomialGNonneg F.toTensorValuation y).sSupGNonnegSSup (X := (a.mul b).X) (a.mul b).T (a.mul b).wt + (a.finsuppStrictBound + b.finsuppStrictBound) = _
  rw [h2, zModMaskRightNeZeroOfMul, zModMaskRightNeZeroOfMul]
  ring

open Classical in
@[reducible] def productSubmodules {M : Type} [Fintype M] (Y : M → KroneckerMapTraceEnd) : KroneckerMapTraceEnd where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  finsuppStrictBound := ∑ m, (Y m).finsuppStrictBound

theorem product_submodules_eq_sum {M : Type} [Fintype M] (Y : M → KroneckerMapTraceEnd) (z : ∀ p, (productSubmodules Y).X p) :
    (productSubmodules Y).supportLeUniv z = ∑ m, (Y m).supportLeUniv fun l => z ⟨m, l⟩ := by
  have : (productSubmodules Y).supportLeUniv z = ∑ p : Σ m, (Y m).V, (Y p.1).wt p.2 (z p) + ∑ m, (Y m).finsuppStrictBound := rfl
  rw [this, Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem product_submodules_ne_zero {M : Type} [Fintype M] {Y : M → KroneckerMapTraceEnd} (h : ∀ m, (Y m).T ≠ 0) : (productSubmodules Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem product_submodules_gt_product_submodules {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → KroneckerMapTraceEnd) :
    (productSubmodules Y).MatrixTranslateIsSymmPhaseCases (productSubmodules fun m => Y (e m)) :=
  MatrixTranslateIsSymmPhaseCases.finite_range_bdd_above (a := productSubmodules Y) (b := productSubmodules fun m => Y (e m)) (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => by
      rw [product_submodules_eq_sum, product_submodules_eq_sum]
      exact (e.sum_comp fun m => (Y m).supportLeUniv fun l => z ⟨m, l⟩).ge

theorem product_submodules_eq_sum_planar_tensor_families {M : Type} [Fintype M] [IsEmpty M] (Y : M → KroneckerMapTraceEnd) (h : ∀ m, (Y m).T ≠ 0) :
    (productSubmodules Y).zModMaskRightNeZeroOfMul F = ∑ m, (Y m).zModMaskRightNeZeroOfMul F := by
  rw [subsingleton_elim_eq F (a := productSubmodules Y) ⟨fun p => isEmptyElim p.1⟩ (product_submodules_ne_zero h)]
  simp

theorem product_submodules_identity_product_submodules {M : Type} [Fintype M] (Y : Option M → KroneckerMapTraceEnd) (h : ∀ m, (Y m).T ≠ 0) :
    (productSubmodules Y).zModMaskRightNeZeroOfMul F = ((Y none).mul (productSubmodules fun m => Y (some m))).zModMaskRightNeZeroOfMul F := by
  refine le_antisymm (MatrixTranslateIsSymmPhaseCases.z_mod_bound F ?_ (product_submodules_ne_zero h)) (MatrixTranslateIsSymmPhaseCases.z_mod_bound F ?_ (value_ne_zero_product_submodules (h _) (product_submodules_ne_zero fun _ => h _)))
  · refine MatrixTranslateIsSymmPhaseCases.finite_range_bdd_above (a := productSubmodules Y) (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ _ => True) (Sum.rec (fun _ x => x) fun _ x => x)
      (fun z _ => by exact Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((product_submodules_eq_sum Y z).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (inl_identity_mv_polynomial_matrix_loc ..).trans (congrArg _ (product_submodules_eq_sum ..))).le
  · refine MatrixTranslateIsSymmPhaseCases.finite_range_bdd_above (b := productSubmodules Y)
      (fun p => match p with | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩)
      (fun p => match p with | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl) (fun _ _ => True)
      (fun p => match p with | ⟨none, _⟩ => fun x => x | ⟨some _, _⟩ => fun x => x)
      (fun z _ => Eq.symm (Fintype.prod_option _)) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((product_submodules_eq_sum ..).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (inl_identity_mv_polynomial_matrix_loc ..).trans (congrArg _ (product_submodules_eq_sum ..))).ge

theorem product_submodules_eq_sum_product_submodules {M : Type} [Fintype M] (Y : M → KroneckerMapTraceEnd) (h : ∀ m, (Y m).T ≠ 0) : (productSubmodules Y).zModMaskRightNeZeroOfMul F = ∑ m, (Y m).zModMaskRightNeZeroOfMul F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → KroneckerMapTraceEnd, (∀ m, (Y m).T ≠ 0) → (productSubmodules Y).zModMaskRightNeZeroOfMul F = ∑ m, (Y m).zModMaskRightNeZeroOfMul F)
    (fun M' M _ e ih Y h => ?_) (fun Y h => ?_) (fun M _ ih Y h => ?_) M
  · let : Fintype M' := .ofEquiv M e.symm
    rw [← e.sum_comp, ← ih (fun m => Y (e m)) fun m => h _]
    refine le_antisymm (MatrixTranslateIsSymmPhaseCases.z_mod_bound F (product_submodules_gt_product_submodules e Y) (product_submodules_ne_zero h)) ?_
    have := MatrixTranslateIsSymmPhaseCases.z_mod_bound F (product_submodules_gt_product_submodules e.symm fun m => Y (e m)) (product_submodules_ne_zero fun m => h _)
    simpa only [e.apply_symm_apply] using this
  · exact product_submodules_eq_sum_planar_tensor_families F Y h
  · rw [product_submodules_identity_product_submodules F Y h, submatrix_identity_product_submodules F (h _) (product_submodules_ne_zero fun _ => h _), ih _ fun _ => h _, Fintype.sum_option]

@[reducible] def pow (a : KroneckerMapTraceEnd) (n : ℕ) : KroneckerMapTraceEnd where
  V := a.V
  X v := Fin n → a.X v
  T := tensorPower n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  finsuppStrictBound := n * a.finsuppStrictBound

theorem mul_identity_product_submodules (ha : a.T ≠ 0) (n : ℕ) : (pow a n).zModMaskRightNeZeroOfMul F = n * a.zModMaskRightNeZeroOfMul F := by
  rw [zModMaskRightNeZeroOfMul, zModMaskRightNeZeroOfMul, mul_add, ← GNonnegMonoGNonnegData.s_sup_identity_padic_tensor_valuations _ ha]

theorem sum_identity_product_submodules (a : KroneckerMapTraceEnd) (n : ℕ) (z : ∀ v, (pow a n).X v) : (pow a n).supportLeUniv z = ∑ i, a.supportLeUniv fun v => z v i := by
  have : (pow a n).supportLeUniv z = ∑ v : a.V, ∑ i, a.wt v (z v i) + n * a.finsuppStrictBound := rfl
  rw [this, sum_comm]
  simp [supportLeUniv, sum_add_distrib]

open Classical in
@[reducible] def lab (a : KroneckerMapTraceEnd) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) : KroneckerMapTraceEnd :=
  { pow a n with T := fun z => if logLeFinrank c (z u) = k then tensorPower n a.T z else 0 }

theorem s_bound_product_submodules (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (lab a u c n k).T ≠ 0 → (lab a u c n k).zModMaskRightNeZeroOfMul F ≤ n * s) : a.zModMaskRightNeZeroOfMul F ≤ s := by
  classical
  rw [zModMaskRightNeZeroOfMul, ← le_sub_iff_add_le]
  refine GNonnegMonoGNonnegData.s_bound_ite_apply_res _ ha fun n τ hp => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hp
  have hT (z : ∀ v, Fin n → a.X v) (hz : ∀ v, logLeFinrank (fun a => a) (z v) = τ v) :
      zMemRange (fun _ a => a) a.T n τ z = (lab a u c n (logLeFinrank c (z₀ u))).T z :=
    (ite_eq_left_eq _ _ hz).trans
      (ite_eq_left (key_sum_identity_eq c ((hz u).trans (fin_prod_fin_equiv_eq hz₀ u).symm))).symm
  have h0 : (lab a u c n (logLeFinrank c (z₀ u))).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, hT z₀ (fin_prod_fin_equiv_eq hz₀) ▸ hz₀⟩
  have h1 := (polynomialGNonneg F.toTensorValuation a.y).add_le_mul_ite_apply_res (n := 1) (T := (lab a u c n (logLeFinrank c (z₀ u))).T)
    (wt := (pow a n).wt) (w := gNonneg a.wt τ) (fun _ x _ => x) (fun v x => logLeFinrank (fun a => a) x = τ v)
    (fun z hz => by simp [tensorPower, hT z hz]) (fun _ => value_eq_zero_matrix _ _)
    (fun z hz => by simp [sum_identity_max_absolute_value a.wt hz]) hp
  have h2 : (polynomialGNonneg F.toTensorValuation a.y).sSupGNonnegSSup (lab a u c n (logLeFinrank c (z₀ u))).T (pow a n).wt + n * a.finsuppStrictBound ≤ n * s := h n _ h0
  rw [Nat.cast_one, one_mul] at h1
  linarith

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
