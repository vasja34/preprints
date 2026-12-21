-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.IteNeRightIffReducible

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory
open Flat (vleft)

theorem ite_congr_propext_eq {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → EuclideanPlane) (z : Fin 2 → M) :
    (KroneckerMapTraceEnd.mvPolynomialIdentity M y).T z = if z 0 = z 1 then 1 else 0 := by
  refine ite_congr (propext ⟨fun h => h 0 1, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  simp [Fin.forall_fin_two, h]

theorem value_eq_zero_mv_polynomial_eq_aeval {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) (z) : (KroneckerMapTraceEnd.mvPolynomialIdentity M y).supportLeUniv z = 0 := by
  simp [KroneckerMapTraceEnd.supportLeUniv, KroneckerMapTraceEnd.mvPolynomialIdentity]

theorem inl_identity_mv_polynomial_matrix_loc (a b : KroneckerMapTraceEnd) (z) : (a.mul b).supportLeUniv z = a.supportLeUniv (fun v => z (.inl v)) + b.supportLeUniv fun v => z (.inr v) := by
  have : (a.mul b).supportLeUniv z = (∑ v, a.wt v (z (.inl v)) + ∑ v, b.wt v (z (.inr v))) + (a.finsuppStrictBound + b.finsuppStrictBound) :=
    congrArg (· + (a.finsuppStrictBound + b.finsuppStrictBound)) (Fintype.sum_sum_type _)
  rw [this]
  simp only [KroneckerMapTraceEnd.supportLeUniv]
  ring

theorem exp_identity_flat_evaluations (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : EuclideanPlane) :
    (KroneckerMapTraceEnd.mvPolynomialIdentity M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  classical
  have h0 : (KroneckerMapTraceEnd.mvPolynomialIdentity M ![p, q]).T ≠ 0 := fun h => by
    have := (ite_congr_propext_eq _ fun _ => Classical.arbitrary M).symm.trans (congrFun h _)
    exact one_ne_zero ((ite_eq_left rfl).symm.trans this)
  rw [KroneckerMapTraceEnd.ex, ite_eq_right h0, KroneckerMapTraceEnd.z_mod_eq_vleft, vleft_eq_dist]

namespace SubringIsomorphic
variable {H : PostCarrierPostNode} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def existsMatrixDiagonal (J : Type) [Fintype J] (X : SubringIsomorphic H K) : SubringIsomorphic H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section existsMatrixDiagonal
variable {J J' : Type} [Fintype J] [Fintype J'] (X : SubringIsomorphic H K)

omit [Fintype K] in
theorem ite_congr_propext (e : J → J') (he : Function.Injective e) : (existsMatrixDiagonal J X).MeasureSubgroupEquivCondition (existsMatrixDiagonal J' X) := by
  classical
  exact .ite_mul_ite_ne_right_iff (Prod.map e id) (Prod.map e id)
    (fun _ _ => funext₂ fun _ _ => ite_congr (propext he.eq_iff.symm) (fun _ => rfl) fun _ => rfl) fun _ => le_rfl

omit [Fintype K] in
theorem elim_inl_mv_polynomial_eq_aeval : (existsMatrixDiagonal (Option J) X).MeasureSubgroupEquivCondition (X ⊞ existsMatrixDiagonal J X) := by
  classical
  refine .ite_mul_ite_ne_right_iff (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) ?_ ?_
  · rintro ⟨_ | j, a⟩ ⟨_ | j', b⟩ <;> funext k x
    exacts [by simp, by simp, by simp, ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl]
  · rintro ⟨_ | j, a⟩ <;> exact le_rfl

omit [Fintype K] in
theorem elim_exacts : (X ⊞ existsMatrixDiagonal J X).MeasureSubgroupEquivCondition (existsMatrixDiagonal (Option J) X) := by
  classical
  refine .ite_mul_ite_ne_right_iff (Sum.elim (Prod.mk none) (Prod.map some id)) (Sum.elim (Prod.mk none) (Prod.map some id)) ?_ ?_
  · rintro (a | ⟨j, a⟩) (b | ⟨j', b⟩) <;> funext k x
    exacts [by simp, by simp, by simp, (ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl).symm]
  · rintro (a | ⟨j, a⟩) <;> exact le_rfl

theorem exp_identity_mv_polynomial_eq_aeval [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (existsMatrixDiagonal J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b : KroneckerMapTraceEnd := (KroneckerMapTraceEnd.mvPolynomialIdentity J ![0, !₂[0, h]]).mul (X.recZMod h s)
  let r : (∀ v, ((existsMatrixDiagonal J X).recZMod h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec ![(x .o).1, (x .z).1] (WeierstrassCurveSubmodule.recIsomorphic (x .o).2 (x .z).2 (x .t) fun l => x (.hidImpl l))
  have key : ((existsMatrixDiagonal J X).recZMod h s).ZXCondition b ∧ b.ZXCondition ((existsMatrixDiagonal J X).recZMod h s) := by
    refine push_inj r ?_ (fun x x' e => ?_) (fun x => ?_) (fun x _ => ?_) fun x _ => ?_
    · rintro (i | _ | _ | _ | l) x₁ x₂ e
      · fin_cases i
        exacts [congrArg Prod.fst (e .o rfl), congrArg Prod.fst (e .z rfl)]
      exacts [congrArg Prod.snd (e .o rfl), congrArg Prod.snd (e .z rfl), e .t rfl, e (.hidImpl l) rfl]
    · funext v
      rcases v with _ | _ | _ | l
      exacts [Prod.ext (congrFun e (.inl (0 : Fin 2))) (congrFun e (.inr .o)),
        Prod.ext (congrFun e (.inl (1 : Fin 2))) (congrFun e (.inr .z)), congrFun e (.inr .t),
        congrFun e (.inr (.hidImpl l))]
    · refine Eq.trans ?_ (congrArg (· * _) (ite_congr_propext_eq _ _).symm)
      exact (ite_congr rfl (fun _ => (one_mul _).symm) fun _ => (zero_mul _).symm).trans (ite_mul _ _ _ _).symm
    · refine ⟨WeierstrassCurveSubmodule.recIsomorphic (x (.inl (0 : Fin 2)), x (.inr .o)) (x (.inl (1 : Fin 2)), x (.inr .z)) (x (.inr .t))
        fun l => x (.inr (.hidImpl l)), funext ?_⟩
      rintro (i | _ | _ | _ | l)
      · fin_cases i <;> rfl
      all_goals rfl
    · obtain ⟨a, c, k, x, rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial x
      rw [rec_z_mod_eq_sum, inl_identity_mv_polynomial_matrix_loc]
      exact ((congrArg₂ (· + ·) (value_eq_zero_mv_polynomial_eq_aeval _ _) (rec_z_mod_eq_sum X h s a.2 c.2 k x)).trans (zero_add _)).symm
  refine (le_antisymm (key.1.sum_le_card F hG) (key.2.sum_le_card F hG)).trans ?_
  rw [KroneckerMapTraceEnd.mul_identity_exp_mul_refl_trans_gen, exp_identity_flat_evaluations, dist_eq_t hh]
end existsMatrixDiagonal

theorem sym_distinct_le_exp [Nonempty K] (P : SubringIsomorphic H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.symDistinct K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b : KroneckerMapTraceEnd := (P.recZMod h h).mul (KroneckerMapTraceEnd.mvPolynomialIdentity K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.symDistinct K).recZMod h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec (WeierstrassCurveSubmodule.recIsomorphic (x .o) (x .z).1.1 (x .z).1.2 fun l => x (.hidImpl l)) ![(x .z).2, x .t]
  have key : ((P.symDistinct K).recZMod h s).ZXCondition b := by
    refine key_prod_ite_zero r ?_ (fun x => ?_) fun x _ => ?_
    · rintro ((_ | _ | _ | l) | i) x₁ x₂ e
      exacts [e .o rfl, congrArg (·.1.1) (e .z rfl), congrArg (·.1.2) (e .z rfl), e (.hidImpl l) rfl,
        by fin_cases i; exacts [congrArg Prod.snd (e .z rfl), e .t rfl]]
    · refine Eq.trans ?_ (congrArg (_ * ·) (ite_congr_propext_eq _ _).symm)
      exact (ite_congr rfl (fun _ => (mul_one _).symm) fun _ => (mul_zero _).symm).trans (mul_ite _ _ _ _).symm
    · obtain ⟨a, c, k, x, rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial x
      rw [rec_z_mod_eq_sum, inl_identity_mv_polynomial_matrix_loc]
      exact ((congrArg₂ (· + ·) (rec_z_mod_eq_sum P h h a c.1.1 c.1.2 x) (value_eq_zero_mv_polynomial_eq_aeval _ _)).trans (add_zero _)).ge
  refine (key.sum_le_card F hG).trans_eq ?_
  rw [KroneckerMapTraceEnd.mul_identity_exp_mul_refl_trans_gen, exp_identity_flat_evaluations, dist_eq_sub hs]

open Classical in
@[reducible] def submoduleMembershipSumProductFormulas (H : PostCarrierPostNode) (K : Type) [Fintype K] : SubringIsomorphic H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem exp_le_submodule_membership [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (submoduleMembershipSumProductFormulas H K).ex F h s G := by
  classical
  have key : (KroneckerMapTraceEnd.mvPolynomialIdentity K ![0, !₂[0, s]]).ZXCondition ((submoduleMembershipSumProductFormulas H K).recZMod h s) := by
    refine key_prod_ite_zero (fun x : Fin 2 → K => WeierstrassCurveSubmodule.recIsomorphic (x 0) () (x 1) H.blank) ?_ (fun x => ?_) fun x _ => ?_
    · rintro (_ | _ | _ | l) x₁ x₂ e
      exacts [e (0 : Fin 2) rfl, rfl, e (1 : Fin 2) rfl, rfl]
    · exact (ite_congr_propext_eq _ _).trans (ite_congr (propext (and_iff_left rfl).symm) (fun _ => rfl) fun _ => rfl)
    · exact (value_eq_zero_mv_polynomial_eq_aeval _ _).trans_le (rec_z_mod_identity (submoduleMembershipSumProductFormulas H K) h s _ _ _).ge
  refine le_of_eq_of_le ?_ (key.sum_le_card F hG)
  rw [exp_identity_flat_evaluations, dist_eq_t hs]

open Classical in
@[reducible] def mvPolynomialEqAeval (H : PostCarrierPostNode) (k₀ : K) (g : ℝ) : SubringIsomorphic H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem eval_ne_zero_mv_polynomial_eq_aeval (k₀ : K) (g : ℝ) (hG : 0 < G) : (mvPolynomialEqAeval H k₀ g).ex F h s G = Real.exp (g / G) := by
  classical
  let b : KroneckerMapTraceEnd := (KroneckerMapTraceEnd.mvPolynomialIdentity (V := Empty) Unit Empty.elim).up g
  have hb : ∀ x, b.T x = 1 := fun x => by simp [b, KroneckerMapTraceEnd.up, KroneckerMapTraceEnd.mvPolynomialIdentity]
  have hx : ((mvPolynomialEqAeval H k₀ g).recZMod h s).T (WeierstrassCurveSubmodule.recIsomorphic () () k₀ H.blank) = 1 := ite_eq_left ⟨rfl, rfl⟩
  have key : b.ZXCondition ((mvPolynomialEqAeval H k₀ g).recZMod h s) ∧ ((mvPolynomialEqAeval H k₀ g).recZMod h s).ZXCondition b := by
    refine push_inj (fun _ => WeierstrassCurveSubmodule.recIsomorphic () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext fun e : Empty => e.elim) (fun x => (hb x).trans hx.symm) (fun x h0 => ?_) fun x _ => ?_
    · obtain ⟨a, c, k, x, rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial x
      obtain ⟨rfl, rfl⟩ : k = k₀ ∧ x = H.blank := (ite_ne_right_iff.1 h0).1
      exact ⟨fun e : Empty => e.elim, rfl⟩
    · rw [rec_z_mod_identity]
      simp [b, KroneckerMapTraceEnd.supportLeUniv, KroneckerMapTraceEnd.up, KroneckerMapTraceEnd.mvPolynomialIdentity]
  have h0 : b.T ≠ 0 := fun e => one_ne_zero ((hb fun e : Empty => e.elim).symm.trans (congrFun e _))
  refine (le_antisymm (key.2.sum_le_card F hG) (key.1.sum_le_card F hG)).trans ?_
  rw [KroneckerMapTraceEnd.ex, ite_eq_right h0, KroneckerMapTraceEnd.z_mod_identity_exp_mul_refl_trans_gen, KroneckerMapTraceEnd.z_mod_eq_vleft]
  simp

theorem rec_z_mod_le_rfl_le (P : SubringIsomorphic H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (key_prod_ite_zero (a := P.recZMod h s) (b := P.recZMod h' s) id ?_ (fun _ => rfl) fun _ _ => le_rfl).sum_le_card F hG
  rintro (_ | _ | _ | l) x₁ x₂ e
  exacts [e .o rfl, Subsingleton.elim (α := P.Z) _ _, e .t rfl, e (.hidImpl l) rfl]

end SubringIsomorphic
end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
