-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.KroneckerTrace
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.PolynomialFlatBound
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Pattern
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ExpBound

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (vleft)

def ExpMulCondition (F F' : Flat) : Prop := ∀ x : LabelledTensor EuclideanPlane, F'.val x = F.val { x with y := fun v => recKroneckerTrace (x.y v) }

def KroneckerMapTraceEnd.ExpMulConditionExpMulReflTransGen (a : KroneckerMapTraceEnd) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace KroneckerMapTraceEnd
variable (F : Flat) {G : ℝ} {a b c : KroneckerMapTraceEnd}

theorem value_nonneg_exp_mul_refl_trans_gen (G : ℝ) (a : KroneckerMapTraceEnd) : 0 ≤ a.ex F G := by
  unfold ex
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem exp_identity_exp_mul_refl_trans_gen (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.zModMaskRightNeZeroOfMul F / G) := ite_eq_right h
theorem value_eq_zero_exp_mul_refl_trans_gen (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

theorem exp_bound_exp_mul_refl_trans_gen (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.zModMaskRightNeZeroOfMul F ≤ b.zModMaskRightNeZeroOfMul F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases h0 : a.T = 0
  · exact (value_eq_zero_exp_mul_refl_trans_gen F G h0).trans_le (mul_nonneg (value_nonneg_exp_mul_refl_trans_gen F G b) (Real.exp_pos _).le)
  · rw [exp_identity_exp_mul_refl_trans_gen F G h0, exp_identity_exp_mul_refl_trans_gen F G (h h0).1, ← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h h0).2 hG.le)

theorem exp_bound_le (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.zModMaskRightNeZeroOfMul F ≤ b.zModMaskRightNeZeroOfMul F) : a.ex F G ≤ b.ex F G := by
  simpa using exp_bound_exp_mul_refl_trans_gen F hG (s := 0) (by simpa using h)

theorem value_pos_exp_mul_refl_trans_gen (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := (Real.exp_pos _).trans_eq (exp_identity_exp_mul_refl_trans_gen F G h).symm
theorem pow_identity_exp_mul_refl_trans_gen (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : KroneckerMapTraceEnd) : a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases h0 : a.T = 0
  · rw [value_eq_zero_exp_mul_refl_trans_gen F G h0, value_eq_zero_exp_mul_refl_trans_gen F G' h0, Real.zero_rpow (div_pos hG hG').ne']
  · rw [exp_identity_exp_mul_refl_trans_gen F G h0, exp_identity_exp_mul_refl_trans_gen F G' h0, ← Real.exp_mul, div_mul_div_cancel₀ hG.ne']

theorem z_mod_identity_exp_mul_refl_trans_gen (a : KroneckerMapTraceEnd) (c : ℝ) : (a.up c).zModMaskRightNeZeroOfMul F = a.zModMaskRightNeZeroOfMul F + c := (add_assoc ..).symm
theorem exp_identity_eval_eq_zero (a : KroneckerMapTraceEnd) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [value_eq_zero_exp_mul_refl_trans_gen F G h0, value_eq_zero_exp_mul_refl_trans_gen F G (a := a.up c) h0, mul_zero]
  · rw [exp_identity_exp_mul_refl_trans_gen F G h0, exp_identity_exp_mul_refl_trans_gen F G (a := a.up c) h0, z_mod_identity_exp_mul_refl_trans_gen, add_div, Real.exp_add, mul_comm]

theorem ZXCondition.refl_impl (a : KroneckerMapTraceEnd) : a.ZXCondition a := Relation.ReflTransGen.refl
theorem ZXCondition.trans (h : a.ZXCondition b) (h' : b.ZXCondition c) : a.ZXCondition c := Relation.ReflTransGen.trans h h'
theorem MatrixTranslateIsSymmPhaseCases.eval_distinct (h : a.MatrixTranslateIsSymmPhaseCases b) : a.ZXCondition b := Relation.ReflTransGen.single h

theorem ZXCondition.loc_comap_submodule (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.supportLeUniv z ≤ b.supportLeUniv fun v => r v (z (h v))) : a.ZXCondition b :=
  MatrixTranslateIsSymmPhaseCases.eval_distinct (IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.loc_comap_submodule h hy f r hT hw)
theorem ZXCondition.z_mod_bound (h : a.ZXCondition b) (h0 : a.T ≠ 0) : a.zModMaskRightNeZeroOfMul F ≤ b.zModMaskRightNeZeroOfMul F := IteNeRightIffFlatTheory.ZXCondition.z_mod_bound F h h0
theorem ZXCondition.sum_le_card (h : a.ZXCondition b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  exp_bound_le F hG fun h0 => ⟨IteNeRightIffFlatTheory.ZXCondition.lam_ne_zero h h0, IteNeRightIffFlatTheory.ZXCondition.z_mod_bound F h h0⟩
theorem TotalDegreeTopCondition.sum_le_card (h : a.TotalDegreeTopCondition b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  exp_bound_le F hG fun h0 => ⟨IteNeRightIffFlatTheory.TotalDegreeTopCondition.lam_ne_zero h h0, IteNeRightIffFlatTheory.TotalDegreeTopCondition.z_mod_bound F h h0⟩

theorem submatrix_identity_product_submodules (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).zModMaskRightNeZeroOfMul F = a.zModMaskRightNeZeroOfMul F + b.zModMaskRightNeZeroOfMul F := IteNeRightIffFlatTheory.submatrix_identity_product_submodules F ha hb
theorem mul_identity_exp_mul_refl_trans_gen (a b : KroneckerMapTraceEnd) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [value_eq_zero_exp_mul_refl_trans_gen F G ha, zero_mul]
    exact value_eq_zero_exp_mul_refl_trans_gen F G (funext fun _ => mul_eq_zero_of_left (congrFun ha _) _)
  by_cases hb : b.T = 0
  · rw [value_eq_zero_exp_mul_refl_trans_gen F G hb, mul_zero]
    exact value_eq_zero_exp_mul_refl_trans_gen F G (funext fun _ => mul_eq_zero_of_right _ (congrFun hb _))
  rw [exp_identity_exp_mul_refl_trans_gen F G ha, exp_identity_exp_mul_refl_trans_gen F G hb, exp_identity_exp_mul_refl_trans_gen F G (IteNeRightIffFlatTheory.value_ne_zero_product_submodules ha hb), submatrix_identity_product_submodules F ha hb, add_div,
    Real.exp_add]

theorem z_mod_eq_vleft {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → EuclideanPlane) :
    (mvPolynomialIdentity M y).zModMaskRightNeZeroOfMul F = vleft y * Real.log (Fintype.card M) := by
  classical
  have hT : (mvPolynomialIdentity M y).T = equalityTensor (A := M) univ := funext fun z : V → M => by
    by_cases h : ∀ u v, z u = z v
    · exact (ite_eq_left h).trans (ite_eq_left fun u _ v _ => h u v).symm
    · exact (ite_eq_right h).trans (ite_eq_right fun h' => h fun u v => h' u (mem_univ u) v (mem_univ v)).symm
  rw [← IteNeRightIffFlatTheory.vleft_identity F, ← F.mv_polynomial_identity, ← polynomial_g_nonneg_eq_polynomial, ← GNonnegMonoGNonnegData.s_sup_identity_polynomial_g_nonneg _ (ne_iff_arbitrary _)]
  exact (add_zero _).trans (congrArg (fun T => (polynomialGNonneg F.toTensorValuation y).sSupGNonnegSSup (X := fun _ => M) T 0) hT)

theorem has_sum_gt_factorial {ι : Type} [Fintype ι] (a : KroneckerMapTraceEnd) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G) (h : vleft a.y ≤ G) :
    (a.evalIffShift (∑ i, T i)).ex F G ≤ ∑ i, (a.evalIffShift (T i)).ex F G := by
  classical
  by_cases h0 : ∑ i, T i = 0
  · exact (value_eq_zero_exp_mul_refl_trans_gen F G (a := a.evalIffShift _) h0).trans_le (sum_nonneg fun _ _ => value_nonneg_exp_mul_refl_trans_gen ..)
  have h1 := mul_le_mul_of_nonneg_right
    ((polynomialGNonneg F.toTensorValuation a.y).exp_distinct T a.wt ((IteNeRightIffFlatTheory.vleft_identity F a.y).trans_le h) hG h0) (Real.exp_pos (a.finsuppStrictBound / G)).le
  rw [← Real.exp_add, ← add_div, sum_mul, sum_filter] at h1
  refine (exp_identity_exp_mul_refl_trans_gen F G (a := a.evalIffShift _) h0).trans_le (h1.trans_eq (sum_congr rfl fun i _ => ?_))
  split_ifs with hi
  · rw [← Real.exp_add, ← add_div]
    exact (exp_identity_exp_mul_refl_trans_gen F G (a := a.evalIffShift _) hi).symm
  · exact (value_eq_zero_exp_mul_refl_trans_gen F G (a := a.evalIffShift _) (not_not.1 hi)).symm

open Classical in
theorem sum_bound_exp_mul_refl_trans_gen {M : Type} [Fintype M] (a : KroneckerMapTraceEnd) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.ExpMulConditionExpMulReflTransGen S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ vleft fun v : S => a.y v) :
    ∑ m, (a.evalIffShift fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  set T : M → (∀ v, a.X v) → ℚ := fun m x => if c v₀ (x v₀) = m then a.T x else 0 with hT
  by_cases h0 : a.T = 0
  · refine (sum_eq_zero fun m _ => value_eq_zero_exp_mul_refl_trans_gen F G (funext fun x => ?_)).trans_le (value_nonneg_exp_mul_refl_trans_gen ..)
    exact (ite_congr rfl (fun _ => congrFun h0 x) fun _ => rfl).trans (ite_self _)
  rw [exp_identity_exp_mul_refl_trans_gen F G h0, ← Fintype.sum_subtype_add_sum_subtype (T · ≠ 0),
    sum_eq_zero (s := (univ : Finset {m // ¬T m ≠ 0})) fun m _ => value_eq_zero_exp_mul_refl_trans_gen F G (not_not.1 m.2), add_zero]
  exact (sum_congr rfl fun m _ => exp_identity_exp_mul_refl_trans_gen F G m.2).trans_le
    (IteNeRightIffFlatTheory.exp_bound_ite_ne_right_iff_flat_theory F a S c hc h₀ hG h (fun m : {m // T m ≠ 0} => m.1) (fun m => m.2) Subtype.val_injective)

theorem exp_bound_decidable_eq {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : KroneckerMapTraceEnd) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.ExpMulConditionExpMulReflTransGen S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → EuclideanPlane) (hG : 0 < G) :
    (a.recGt v₀ (c v₀) q).ex F G ≤ a.ex F G *
      Real.exp ((vleft (Sum.elim (fun v : S => a.y v) q) - vleft fun v : S => a.y v) * Real.log (Fintype.card M) / G) :=
  exp_bound_exp_mul_refl_trans_gen F hG fun h => by
    classical
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    have h0 : a.T ≠ 0 := Function.ne_iff.2 ⟨_, (ite_ne_right_iff.1 hz).2⟩
    exact ⟨h0, IteNeRightIffFlatTheory.vleft_bound_fam_box F a v₀ q c h0 S hc h₀⟩

theorem eval_distinct_exp_mul_refl_trans_gen {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : KroneckerMapTraceEnd) (v₀ : a.V) (c : a.X v₀ → M)
    (q : Q → EuclideanPlane) : a.ZXCondition (a.recGt v₀ c q) := MatrixTranslateIsSymmPhaseCases.eval_distinct (IteNeRightIffFlatTheory.inr_inl_univ a v₀ c q)

theorem exp_bound_group {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M] [MulAction.IsPretransitive Γ M] [Fintype Q]
    [DecidableEq Q] (a : KroneckerMapTraceEnd) (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M) (hc : ∀ g x, c (ρ v₀ g x) = g • c x)
    (q : Q → EuclideanPlane) (hG : 0 < G) :
    a.ex F G * Real.exp ((vleft (Sum.elim a.y q) - vleft a.y) * Real.log (Fintype.card M) / G) ≤
      (a.recGt v₀ c q).ex F G := by
  rw [mul_comm, ← exp_identity_eval_eq_zero]
  refine exp_bound_le F hG fun h0 => ⟨IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.lam_ne_zero (IteNeRightIffFlatTheory.inr_inl_univ ..) h0, ?_⟩
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨c', rfl⟩ : ∃ c' : ∀ v, a.X v → M, c' v₀ = c :=
    ⟨Function.update (fun _ _ => c (x v₀)) v₀ c, Function.update_self ..⟩
  exact (z_mod_identity_exp_mul_refl_trans_gen ..).trans_le (IteNeRightIffFlatTheory.vleft_bound_planar_tensor_families F a v₀ q c' ρ h0 hT hw hc)

theorem z_mod_bound_exp_mul_refl_trans_gen {M : Type} [Fintype M] (a : KroneckerMapTraceEnd) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → KroneckerMapTraceEnd)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.recPlanarTensorFamilies v₀ fun x => (Y (c x)).zModMaskRightNeZeroOfMul F).ex F G ≤ (a.recInlKroneckerTrace v₀ c Y).ex F G :=
  exp_bound_le F hG fun h0 => ⟨IteNeRightIffFlatTheory.value_ne_zero_pattern v₀ c h0 hY, IteNeRightIffFlatTheory.z_mod_bound_pattern F v₀ c h0 hY⟩

open Classical in
theorem z_mod_bound_kronecker_map_trace_end {M : Type} [Fintype M] (a : KroneckerMapTraceEnd) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.ExpMulConditionExpMulReflTransGen S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → KroneckerMapTraceEnd) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.recInlKroneckerTrace v₀ (c v₀) Y).ex F G ≤ (a.recPlanarTensorFamilies v₀ fun x => (Y (c v₀ x)).zModMaskRightNeZeroOfMul F).ex F G *
      Real.exp ((vleft (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) - vleft fun v : S => a.y v) *
        Real.log (Fintype.card M) / G) := by
  refine le_trans ?_ (exp_bound_decidable_eq F (a.recPlanarTensorFamilies v₀ fun x => (Y (c v₀ x)).zModMaskRightNeZeroOfMul F) S c hc h₀ _ hG)
  refine le_trans (exp_bound_le F hG fun h => ?_) ((IteNeRightIffFlatTheory.rec_gt_inl v₀ (c v₀) _ _).eval_distinct.sum_le_card F hG)
  have h0 : a.T ≠ 0 := fun h0 => h (funext fun _ => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.lam_ne_zero (IteNeRightIffFlatTheory.inr_inl_univ a v₀ (c v₀) fun p : Σ m, (Y m).V => (Y p.1).y p.2) h0
  exact ⟨h1, IteNeRightIffFlatTheory.z_mod_le_rec_gt F v₀ (c v₀) h0 hY⟩

theorem add_le_pow_exp_mul_refl_trans_gen (a : KroneckerMapTraceEnd) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hG : 0 < G) :
    (a.leftInvSourceEq ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.leftInvSourceEq y w c).ex F G ^ (1 - θ) * (a.leftInvSourceEq y' w' c').ex F G ^ θ := by
  by_cases h0 : a.T = 0
  · exact (ite_eq_left h0).trans_le
      (mul_nonneg (Real.rpow_nonneg (value_nonneg_exp_mul_refl_trans_gen ..) _) (Real.rpow_nonneg (value_nonneg_exp_mul_refl_trans_gen ..) _))
  have h := (s_sup_gt F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) (sub_nonneg.2 hθ.2) hθ.1
    (sub_add_cancel ..)
  have hex (y w c) : (a.leftInvSourceEq y w c).ex F G = Real.exp (((polynomialGNonneg F.toTensorValuation y).sSupGNonnegSSup a.T w + c) / G) := ite_eq_right h0
  rw [hex, hex, hex, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((add_le_add_left h _).trans_eq ?_) hG.le)
  simp only [smul_eq_mul]
  ring

theorem eval_iff_eq_z_mod_exp_mul_refl_trans_gen (hF : F.IsPositivelyHomogeneous) (a : KroneckerMapTraceEnd) {t : ℝ} (ht : 0 ≤ t) : (a.evalIff t).zModMaskRightNeZeroOfMul F = t * a.zModMaskRightNeZeroOfMul F :=
  (congrArg (· + t * a.finsuppStrictBound) (s_sup_identity_planar_tensor_families F hF a.y a.wt ht)).trans (mul_add ..).symm
theorem eval_iff_identity_exp_mul_refl_trans_gen (hF : F.IsPositivelyHomogeneous) (a : KroneckerMapTraceEnd) {t : ℝ} (ht : 0 < t) : (a.evalIff t).ex F (t * G) = a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [value_eq_zero_exp_mul_refl_trans_gen F G h0, value_eq_zero_exp_mul_refl_trans_gen F _ (a := a.evalIff t) h0]
  · rw [exp_identity_exp_mul_refl_trans_gen F G h0, exp_identity_exp_mul_refl_trans_gen F _ (a := a.evalIff t) h0, eval_iff_eq_z_mod_exp_mul_refl_trans_gen F hF a ht.le, mul_div_mul_left _ _ ht.ne']

theorem shift_eq_z_mod (a : KroneckerMapTraceEnd) (h : a.T ≠ 0) (c : EuclideanPlane) : (a.shift c).zModMaskRightNeZeroOfMul F = a.zModMaskRightNeZeroOfMul F :=
  have _ := h
  congrArg (· + a.finsuppStrictBound) (s_sup_identity_congr_arg F a.y a.wt c)

theorem z_mod_identity_planar_tensor_families {F F' : Flat} (h : ExpMulCondition F F') (a : KroneckerMapTraceEnd) : a.zModMaskRightNeZeroOfMul F' = a.matrixGeneralLinearGroup.zModMaskRightNeZeroOfMul F := by
  have h1 (n : ℕ) (R : (∀ v, Fin n → a.X v) → ℚ) : F'.val (labelledTensor R a.y) = F.val (labelledTensor R fun v => recKroneckerTrace (a.y v)) := h _
  change _ = (polynomialGNonneg F.toTensorValuation fun v => recKroneckerTrace (a.y v)).sSupGNonnegSSup a.T a.wt + a.finsuppStrictBound
  simp only [zModMaskRightNeZeroOfMul, GNonnegMonoGNonnegData.sSupGNonnegSSup, polynomial_g_nonneg_eq_polynomial, h1]
end KroneckerMapTraceEnd

theorem exists_flat (F : Flat) (h : F.IsPositivelyHomogeneous) : ∃ F' : Flat, F'.IsPositivelyHomogeneous ∧ ExpMulCondition F F' := exists_flat_convex_hull_perimeters F h
theorem ExpMulCondition.symm {F F' : Flat} (h : ExpMulCondition F F') : ExpMulCondition F' F := fun x => by
  have h2 (p : EuclideanPlane) : recKroneckerTrace (recKroneckerTrace p) = p := by
    ext i
    fin_cases i <;> simp [recKroneckerTrace]
  simp only [h _, h2]

end ArithmeticProofFramework.FlatRealization
