-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.SumEqSubmodule
import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.ExpBound
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.RangeLeMul

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
open Flat (vleft)

def mvPolynomialPolynomial (δ : ℝ) : EuclideanPlane := !₂[-δ, 0]

def expNonnegExpNonnegRangeCons (δ : ℝ) : Fin 2 → EuclideanPlane := ![mvPolynomialPolynomial δ, mvPolynomialPolynomial δ + !₂[0, 1]]

def rangeMemNonunits : Fin 2 → EuclideanPlane := ![0, 0 + !₂[0, 1]]

private theorem zero_add_eq : rangeMemNonunits = ![0, !₂[0, 1]] := by rw [rangeMemNonunits, zero_add]

private theorem fin_cases_eq_exp_nonneg_range_cons (δ : ℝ) : expNonnegExpNonnegRangeCons δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  simp only [expNonnegExpNonnegRangeCons, mvPolynomialPolynomial]
  congr 2
  ext i
  fin_cases i <;> simp

private theorem vleft_identity_exp_nonneg_range_cons {δ : ℝ} (hδ : 0 ≤ δ) : vleft (Sum.elim rangeMemNonunits (expNonnegExpNonnegRangeCons δ)) - vleft rangeMemNonunits = δ := by
  have h0 : (0 : EuclideanPlane) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hr : Set.range (Sum.elim rangeMemNonunits (expNonnegExpNonnegRangeCons δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0, 1]] := by
    rw [Set.Sum.elim_range, zero_add_eq, fin_cases_eq_exp_nonneg_range_cons, h0]
    ext p
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  rw [vleft_identity_exists_flat _ _ hr, vleft_eq_pow (by linarith) (by linarith) zero_le_one, zero_add_eq, vleft_eq_dist,
    dist_zero_left, SinCosTheory.norm_eq_pow]
  simp
  ring

private theorem vleft_bound_exp_nonneg_range_cons {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → EuclideanPlane) {u v : V} (hu : y u = 0)
    (hvImpl : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ vleft (Sum.elim y (expNonnegExpNonnegRangeCons δ)) - vleft y := by
  have : Nonempty V := ⟨u⟩
  rw [zero_add] at hvImpl
  conv_lhs => rw [← vleft_identity_exp_nonneg_range_cons hδ]
  simp only [vleft_eq_range]
  refine SinCosTheory.sub_bound_convex_hull_perimeters (SinCosTheory.is_bounded_range _) (SinCosTheory.is_bounded_range _) (SinCosTheory.is_bounded_range _)
    (SinCosTheory.is_bounded_range _) fun θ => ?_
  have hmono : value_eq_zero_range (Set.range y) θ ≤ value_eq_zero_range (Set.range (Sum.elim y (expNonnegExpNonnegRangeCons δ))) θ :=
    SinCosTheory.range_le_c fun w => SinCosTheory.cos_sin_le_range (Sum.elim y (expNonnegExpNonnegRangeCons δ)) (.inl w) θ
  have edgeRangeLeMul : value_eq_zero_range (Set.range rangeMemNonunits) θ = max (cosSin θ 0) (cosSin θ !₂[0, 1]) := by rw [zero_add_eq, SinCosTheory.range_eq_max]
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have : value_eq_zero_range (Set.range (Sum.elim rangeMemNonunits (expNonnegExpNonnegRangeCons δ))) θ ≤ value_eq_zero_range (Set.range rangeMemNonunits) θ := by
      refine SinCosTheory.range_le_c ?_
      rintro (i | i)
      · exact SinCosTheory.cos_sin_le_range rangeMemNonunits i θ
      · rw [edgeRangeLeMul, fin_cases_eq_exp_nonneg_range_cons]
        have hneg := mul_nonneg hδ hc
        fin_cases i <;> exact SinCosTheory.cos_sin_le_max (by simpa using hneg) (by simp) (by simp)
    linarith
  · have h1 : value_eq_zero_range (Set.range y) θ ≤ value_eq_zero_range (Set.range rangeMemNonunits) θ := edgeRangeLeMul ▸ SinCosTheory.range_le_c fun w =>
      SinCosTheory.cos_sin_le_max (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2
    have h2 : value_eq_zero_range (Set.range (Sum.elim rangeMemNonunits (expNonnegExpNonnegRangeCons δ))) θ ≤ value_eq_zero_range (Set.range (Sum.elim y (expNonnegExpNonnegRangeCons δ))) θ := by
      refine SinCosTheory.range_le_c ?_
      rintro (i | i)
      · rw [zero_add_eq]
        fin_cases i
        exacts [hu ▸ SinCosTheory.cos_sin_le_range (Sum.elim y (expNonnegExpNonnegRangeCons δ)) (.inl u) θ,
          hvImpl ▸ SinCosTheory.cos_sin_le_range (Sum.elim y (expNonnegExpNonnegRangeCons δ)) (.inl v) θ]
      · exact SinCosTheory.cos_sin_le_range (Sum.elim y (expNonnegExpNonnegRangeCons δ)) (.inr i) θ
    linarith

private theorem vleft_identity_flat_evaluations {δ : ℝ} (hδ : 0 ≤ δ) (t : EuclideanPlane) :
    vleft (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => mvPolynomialPolynomial δ + t) - vleft (fun _ : Unit => 0 + t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => mvPolynomialPolynomial δ + t) = Set.range ![0 + t, mvPolynomialPolynomial δ + t] := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
  rw [vleft_identity_exists_flat _ _ hr, vleft_eq_dist, vleft_eq_zero, dist_add_right, dist_zero_left, SinCosTheory.norm_eq_pow]
  simp [mvPolynomialPolynomial, Real.sqrt_sq hδ]

private theorem segment_membership_exp_nonneg_range_cons {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : EuclideanPlane) ∈ segment ℝ (mvPolynomialPolynomial δ) !₂[x, 0] := by
  have hpos : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i
  fin_cases i
  · simp [mvPolynomialPolynomial]; ring
  · simp [mvPolynomialPolynomial]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def axImpl (x : Fin q → ℝ) (r : Fin q) : EuclideanPlane := !₂[x r, 0]

abbrev adjoinIdentityExpNonnegRangeCons (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : KroneckerMapTraceEnd :=
  adjoinIdentity 1 (fun k => recElim n p₀ (axImpl (z k)) (d k)) (fun i => recElim n p₀ (axImpl (x i)) (c i)) m

abbrev adjoinIdentityFlatEvaluations (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × CMFieldPropertiesLogCastSuccFinSum n → ∀ v, (adjoinIdentityExpNonnegRangeCons n m p₀ z d x c).X v :=
  adjoinIdentityTellIteEqLeft 1 m (fun k => recElimSumEqSubmodule p₀ (axImpl (z k)) (d k)) fun i => recElimSumEqSubmodule p₀ (axImpl (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem adjoin_identity_gt_exp_nonneg_range_cons (p₀ : EuclideanPlane) : HaveIPropDecidableCondition (adjoinIdentityExpNonnegRangeCons n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (adjoinIdentityFlatEvaluations n m p₀ z d x c) :=
  adjoin_identity_gt 1 m (fun _ => rec_elim_sum_eq_submodule _ _ _) fun _ => rec_elim_sum_eq_submodule _ _ _

theorem adjoin_identity_eq_log (p₀ : EuclideanPlane) (σ) : (adjoinIdentityExpNonnegRangeCons n m p₀ z d x c).supportLeUniv (adjoinIdentityFlatEvaluations n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) := by
  rw [adjoin_identity_eq_inl, rec_elim_eq_c, rec_elim_eq_c]

private theorem rec_identity_exp_nonneg_range_cons {A : Type} {a : ι → MvPolynomialMatrix A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : recFlatEvaluations a ψ (i, ω) l = recFlatEvaluations a ψ (i', ω') l := by rw [hi, hω]

abbrev adjoinIdentityMatrix (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : KroneckerMapTraceEnd :=
  ext (adjoinIdentityExpNonnegRangeCons n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (adjoinIdentityFlatEvaluations n m 0 z d x c) Prod.snd (expNonnegExpNonnegRangeCons δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (CMFieldPropertiesLogCastSuccFinSum n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem adjoin_identity_bound_exp_nonneg_range_cons {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ} (hG : 0 < G) :
    (adjoinIdentityExpNonnegRangeCons n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) / G) ≤
      (adjoinIdentityMatrix n m δ z d x c).ex F G := by
  have hC := HaveIPropDecidableCondition.exp_bound_have_i_prop_decidable_condition F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (μ := fun σ : κ × ι => m σ.1 σ.2)
    (adjoin_identity_gt_exp_nonneg_range_cons (n := n) m z d x c 0) ?_ ?_ (.inr none)
    ((lab_condition_gt_lab 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2)
    (expNonnegExpNonnegRangeCons δ) hG
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F G _)) hC
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)) hG.le
    refine vleft_bound_exp_nonneg_range_cons hδ _ (u := .inr none) (v := .inl none) rfl rfl ?_
    have top : ∀ p : EuclideanPlane, 0 ≤ p 0 → p 1 = 0 → let p' : EuclideanPlane := p + !₂[0, 1]; 0 ≤ p' 0 ∧ 0 ≤ p' 1 ∧ p' 1 ≤ 1 :=
      fun p h0 h1 => by simp [h0, h1]
    have low : ∀ p : EuclideanPlane, 0 ≤ p 0 → p 1 = 0 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun p h0 h1 => by simp [h0, h1]
    rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩)
    exacts [top 0 le_rfl rfl, top 0 le_rfl rfl, top _ (hz k r) rfl, low 0 le_rfl rfl, low 0 le_rfl rfl,
      low _ (hx i r) rfl]
  · have hg : ∀ (g : ∀ r, Equiv.Perm (Fin (n r))) (p : Fin q → EuclideanPlane) (c : ℝ) l (ω ω' : CMFieldPropertiesLogCastSuccFinSum n),
        recElimSumEqSubmodule 0 p c ω l = recElimSumEqSubmodule 0 p c ω' l → recElimSumEqSubmodule 0 p c (g • ω) l = recElimSumEqSubmodule 0 p c (g • ω') l := by
      rintro g p c (_ | r) ω ω' h
      exacts [congrArg (g • · : CMFieldPropertiesLogCastSuccFinSum n → CMFieldPropertiesLogCastSuccFinSum n) h, congrArg (g r) h]
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ σ' h
    · exact h
    · exact rec_identity (ψ := fun k ω => recElimSumEqSubmodule (n := n) 0 (axImpl (z k)) (d k) (g • ω))
        (ψ' := fun k => recElimSumEqSubmodule (n := n) 0 (axImpl (z k)) (d k)) (j := k) (s := (σ.1.1, σ.2)) (s' := (σ'.1.1, σ'.2))
        (hg g _ _ l) h
    · exact h
    · exact rec_identity (ψ := fun i ω => recElimSumEqSubmodule (n := n) 0 (axImpl (x i)) (c i) (g • ω))
        (ψ' := fun i => recElimSumEqSubmodule (n := n) 0 (axImpl (x i)) (c i)) (j := i) (s := (σ.1.2, σ.2)) (s' := (σ'.1.2, σ'.2))
        (hg g _ _ l) h
  · have hzeroImpl : ∀ {X : Type} (o o' : Option X), o.elim (0 : ℝ) (fun _ => 0) = o'.elim 0 fun _ => 0 := by
      rintro X (_ | _) (_ | _) <;> rfl
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ
    exacts [rfl, hzeroImpl _ _, rfl, hzeroImpl _ _]

theorem adjoin_identity_bound_flat_evaluations [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (adjoinIdentityMatrix n m δ z d x c).ex F G ≤
      (adjoinIdentityExpNonnegRangeCons n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) / G) := by
  have h := (adjoin_identity_gt_exp_nonneg_range_cons (n := n) m z d x c 0).lab_le_exp F Prod.snd rangeMemNonunits ?_ (expNonnegExpNonnegRangeCons δ) hG
  · rwa [vleft_identity_exp_nonneg_range_cons hδ] at h
  · intro u
    fin_cases u
    · exact (lab_condition_gt_lab 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
    · exact (lab_condition_gt_lab_tell_ite_eq_left 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev recElimFlatEvaluations (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : MvPolynomialMatrix (CMFieldPropertiesLogCastSuccFinSum n) :=
  (recElim n (mvPolynomialPolynomial δ) (axImpl x) c).labGtRec (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev recElimExpNonnegRangeCons (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : CMFieldPropertiesLogCastSuccFinSum n → ∀ l, (recElimFlatEvaluations n δ x c).X l :=
  labTellIteEqLeft (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (recElimSumEqSubmodule (mvPolynomialPolynomial δ) (axImpl x) c)

theorem z_x_condition_refl [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r) (c : ℝ) :
    (recElimFlatEvaluations n δ x c).LabConvexHullCondition (recElim n (mvPolynomialPolynomial δ) (axImpl x) c) := by
  obtain ⟨dimSelfSumOfIsEmpty⟩ := ‹Nonempty (CMFieldPropertiesLogCastSuccFinSum n)›
  refine ⟨Fin q, inferInstance, _, inferInstance, _, _, MvPolynomialMatrix.ZXCondition.refl_impl _, fun r => ⟨{none, some r},
    Option.rec (fun ω => ω r) fun r' v => Function.update dimSelfSumOfIsEmpty r' v r, ?_, fun ω y hy => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (segment_membership_exp_nonneg_range_cons hδ (hx r))
    exacts [⟨none, .inl rfl, rfl⟩, ⟨some r, .inr rfl, rfl⟩]
  · obtain rfl := (rec_elim_sum_eq_submodule _ _ _).eq hy
    rintro _ (rfl | rfl)
    exacts [rfl, Function.update_self r _ dimSelfSumOfIsEmpty]

theorem adjoin_identity_le_exp_exp_nonneg_range_cons [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (adjoinIdentityMatrix n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (adjoinIdentityExpNonnegRangeCons n m (mvPolynomialPolynomial δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let χ := fun k => recElimExpNonnegRangeCons n δ (z k) (d k - e)
  let ψ := fun i => recElimExpNonnegRangeCons n δ (x i) (c i - e)
  let χ₀ := fun k => recElimSumEqSubmodule (n := n) 0 (axImpl (z k)) (d k)
  let matrixExpNonnegRangeCons := fun i => recElimSumEqSubmodule (n := n) 0 (axImpl (x i)) (c i)
  have hM := adjoin_identity_gt 1 m (χ := χ) (ψ := ψ) (fun _ => (rec_elim_sum_eq_submodule _ _ _).lab_gt_rec _ _ _)
    fun _ => (rec_elim_sum_eq_submodule _ _ _).lab_gt_rec _ _ _
  refine ((lab_restrict _ _).sum_le_card hM ?_ (fun σ => ?_) F hG).trans (mul_le_mul_of_nonneg_left
    (exp_identity_mul_le_mul_of_nonneg_left_le F hG (fun k => z_x_condition_refl hδ (hz k) _) (fun i => z_x_condition_refl hδ (hx i) _) m)
    (Real.exp_nonneg _))
  · rintro (((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) | u)
    · exact fun _ _ h => h (.inl none) rfl
    · intro σ σ' h
      have hk : σ.1.1 = σ'.1.1 := h (.inl none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (i_identity_tell_ite_eq_left (ψ := χ) (h (.inl (some ⟨σ.1.1, .inr r⟩)) rfl)).2
      exact rec_identity_exp_nonneg_range_cons χ₀ hk hω (some ⟨k, none⟩)
    · exact fun _ _ h => rec_identity (ψ := χ₀) (ψ' := χ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inl (some ⟨k, .inl (some r)⟩)) rfl)
    · exact fun _ _ h => h (.inr none) rfl
    · intro σ σ' h
      have hi : σ.1.2 = σ'.1.2 := h (.inr none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (i_identity_tell_ite_eq_left (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inr r⟩)) rfl)).2
      exact rec_identity_exp_nonneg_range_cons matrixExpNonnegRangeCons hi hω (some ⟨i, none⟩)
    · exact fun _ _ h => rec_identity (ψ := matrixExpNonnegRangeCons) (ψ' := ψ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inr (some ⟨i, .inl (some r)⟩)) rfl)
    · fin_cases u
      · exact fun σ _ h => (i_identity_tell_ite_eq_left (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inl none⟩)) rfl)).2
      · exact fun σ _ h => (i_identity_tell_ite_eq_left (ψ := χ) (h (.inl (some ⟨σ.1.1, .inl none⟩)) rfl)).2
  · rw [lab_identity_restrict, adjoin_identity_eq_log, adjoin_identity_eq_inl, lab_eq_inl_self_sum_of_is_empty, lab_eq_inl_self_sum_of_is_empty, rec_elim_eq_c, rec_elim_eq_c]
    linarith

theorem adjoin_identity_le_exp_flat_evaluations {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (adjoinIdentityExpNonnegRangeCons n m (mvPolynomialPolynomial δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((adjoinIdentityMatrix n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let χ₀ := fun k => recElimSumEqSubmodule (n := n) 0 (axImpl (z k)) (d k)
  let matrixExpNonnegRangeCons := fun i => recElimSumEqSubmodule (n := n) 0 (axImpl (x i)) (c i)
  let χ := fun k => recElimSumEqSubmodule (n := n) (mvPolynomialPolynomial δ) (axImpl (z k)) (d k - e)
  let ψ := fun i => recElimSumEqSubmodule (n := n) (mvPolynomialPolynomial δ) (axImpl (x i)) (c i - e)
  have h₁ := lab_restrict (μ := fun σ => m σ.1.1 σ.1.2) (φ := adjoinIdentityFlatEvaluations n m 0 z d x c) Prod.snd (expNonnegExpNonnegRangeCons δ)
  have h₂ := lab_restrict (μ := fun σ => m σ.1.1 σ.1.2)
    (φ := labRestrict _ (fun σ => m σ.1.1 σ.1.2) (adjoinIdentityFlatEvaluations n m 0 z d x c) Prod.snd (expNonnegExpNonnegRangeCons δ))
    (fun σ => some σ.1.2) fun _ : Unit => mvPolynomialPolynomial δ + 0
  have t₂ := h₁.lab_le_exp F (fun σ => some σ.1.2) (fun _ : Unit => 0 + 0)
    (fun _ _ _ h => congrArg some (h (.inl (.inr none)) (add_zero 0).symm)) (fun _ : Unit => mvPolynomialPolynomial δ + 0) hG
  have t₃ := h₂.lab_le_exp F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
    (fun _ _ _ h => congrArg some (h (.inl (.inl (.inl none))) rfl)) (fun _ : Unit => mvPolynomialPolynomial δ + !₂[0, 1]) hG
  rw [vleft_identity_flat_evaluations hδ] at t₂ t₃
  refine ((adjoin_identity_gt_exp_nonneg_range_cons m z _ x _ _).sum_le_card (lab_restrict _ _) ?_ (fun σ => ?_) F hG).trans
    (mul_le_mul_of_nonneg_left (t₃.trans (mul_le_mul_of_nonneg_right t₂ (Real.exp_nonneg _))) (Real.exp_nonneg _))
  · rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) σ σ' h
    · exact h (.inl (.inl (.inl (.inl none)))) rfl
    · have hk : σ.1.1 = σ'.1.1 := Option.some.inj (h (.inr ()) rfl)
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 1))) rfl
      exact rec_identity_exp_nonneg_range_cons χ hk hω (some ⟨k, none⟩)
    · exact rec_identity (ψ := χ) (ψ' := χ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inl (some ⟨k, some r⟩))))) rfl)
    · exact h (.inl (.inl (.inl (.inr none)))) rfl
    · have hi : σ.1.2 = σ'.1.2 := Option.some.inj (h (.inl (.inr ())) (add_zero _))
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 0))) rfl
      exact rec_identity_exp_nonneg_range_cons ψ hi hω (some ⟨i, none⟩)
    · exact rec_identity (ψ := ψ) (ψ' := matrixExpNonnegRangeCons) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inr (some ⟨i, some r⟩))))) rfl)
  · rw [lab_identity_restrict, lab_identity_restrict, lab_identity_restrict, adjoin_identity_eq_log, adjoin_identity_eq_log]
    linarith

theorem log_card_exp_nonneg_range_cons [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n))
    let L := (adjoinIdentityExpNonnegRangeCons n m (mvPolynomialPolynomial δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (adjoinIdentityExpNonnegRangeCons n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card (Option κ))))) ≤ H := by
  intro e L H
  have he : δ * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) / 1 = 2 * e / 1 := by simp only [e]; ring
  have h1 := (adjoin_identity_bound_exp_nonneg_range_cons F (n := n) m z d x c hδ.le hz hx one_pos).trans
    (adjoin_identity_le_exp_exp_nonneg_range_cons F m z d x c hδ hz hx e one_pos)
  have h2 := adjoin_identity_le_exp_flat_evaluations F (n := n) m z d x c hδ.le e one_pos
  have h3 := adjoin_identity_bound_flat_evaluations F (n := n) m z d x c hδ.le one_pos
  rw [he] at h1 h3
  refine ⟨le_of_mul_le_mul_right (h1.trans_eq (mul_comm _ _)) (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
