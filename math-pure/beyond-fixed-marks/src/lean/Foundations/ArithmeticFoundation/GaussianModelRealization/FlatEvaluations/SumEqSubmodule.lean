-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.TellIteEqLeft

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
open Flat (vleft)

variable (F : Flat) {q : ℕ}

abbrev CMFieldPropertiesLogCastSuccFinSum (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_identity_sum_eq_submodule {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun r _ => by simpa using (hn r).ne']
  simp

open Classical in
def recElim (n : Fin q → ℕ) (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) : MvPolynomialMatrix (CMFieldPropertiesLogCastSuccFinSum n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  hFinitePlaceIdentity := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  finsuppStrictBound := c

variable {n : Fin q → ℕ}

def recElimSumEqSubmodule (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) (ω : CMFieldPropertiesLogCastSuccFinSum n) : ∀ l, (recElim n p₀ p c).X l := Option.rec ω ω

theorem rec_elim_sum_eq_submodule (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) : HaveIPropDecidableConditionTellIteEqLeft (recElim n p₀ p c) (recElimSumEqSubmodule p₀ p c) := by
  refine not_not_in_proof (fun ω => ite_eq_left ⟨rfl, fun _ => rfl⟩) fun ω z hz => ?_
  have h : z none = ω ∧ ∀ i, z (some i) = ω i := not_not.1 fun hNeInProof => hz (ite_eq_right hNeInProof)
  funext l
  rcases l with _ | r
  exacts [h.1, h.2 r]

theorem rec_elim_eq_c (p₀ : EuclideanPlane) (p : Fin q → EuclideanPlane) (c : ℝ) (x) : (recElim n p₀ p c).supportLeUniv x = c :=
  (congrArg (· + c) sum_const_zero).trans (zero_add c)

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def sumEqSubmodule (n : Fin q → ℕ) (y : Fin q → U → EuclideanPlane) : KroneckerMapTraceEnd where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : CMFieldPropertiesLogCastSuccFinSum n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  finsuppStrictBound := 0

theorem tail_gt_sum_eq_submodule (y : Fin q → U → EuclideanPlane) :
    HaveIPropDecidableCondition (sumEqSubmodule n y) (fun _ : CMFieldPropertiesLogCastSuccFinSum n => 1) fun ω (v : Fin q × U) => ω v.1 := fun _ => rfl

theorem value_eq_zero_sum_eq_submodule (y : Fin q → U → EuclideanPlane) (x) : (sumEqSubmodule n y).supportLeUniv x = 0 := (add_zero _).trans sum_const_zero

theorem exp_identity_flat_evaluations [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → EuclideanPlane) (G : ℝ) :
    (KroneckerMapTraceEnd.mvPolynomialIdentity M y).ex F G = Real.exp (vleft y * Real.log (Fintype.card M) / G) := by
  have hT : (KroneckerMapTraceEnd.mvPolynomialIdentity M y).T ≠ 0 := fun h =>
    one_ne_zero ((ite_eq_left fun _ _ => rfl).symm.trans (congrFun h fun _ => Classical.arbitrary M))
  rw [KroneckerMapTraceEnd.ex, ite_eq_right hT, KroneckerMapTraceEnd.z_mod_eq_vleft]

theorem one_identity_sum_eq_submodule (n : Fin 0 → ℕ) (y : Fin 0 → U → EuclideanPlane) {G : ℝ} (hG : 0 < G) : (sumEqSubmodule n y).ex F G = 1 := by
  have h := (m_gt Unit fun _ : Unit => (0 : EuclideanPlane)).reindex_impl (Equiv.ofUnique (CMFieldPropertiesLogCastSuccFinSum n) Unit)
  have coeffExistsEvalIdentity : ∀ x, (KroneckerMapTraceEnd.mvPolynomialIdentity Unit fun _ : Unit => (0 : EuclideanPlane)).supportLeUniv x = 0 := fun _ => (add_zero _).trans sum_const_zero
  have h1 := (tail_gt_sum_eq_submodule y).eval_distinct h (fun v : Fin 0 × U => v.1.elim0) fun _ =>
    ((value_eq_zero_sum_eq_submodule y _).trans (coeffExistsEvalIdentity _).symm).le
  have h2 := h.eval_distinct (tail_gt_sum_eq_submodule y) (fun _ _ _ _ => rfl) fun _ => ((value_eq_zero_sum_eq_submodule y _).trans (coeffExistsEvalIdentity _).symm).ge
  rw [le_antisymm (h1.sum_le_card F hG) (h2.sum_le_card F hG), exp_identity_flat_evaluations]
  simp

theorem tail_identity_sum_eq_submodule [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → EuclideanPlane) {G : ℝ} (hG : 0 < G) :
    (sumEqSubmodule n y).ex F G = (KroneckerMapTraceEnd.mvPolynomialIdentity (Fin (n 0)) (y 0)).ex F G * (sumEqSubmodule (Fin.tail n) (Fin.tail y)).ex F G := by
  have h := ((m_gt (Fin (n 0)) (y 0)).mul (tail_gt_sum_eq_submodule (n := Fin.tail n) (Fin.tail y))).reindex_impl
    (Fin.consEquiv fun r => Fin (n r)).symm
  have hμ : ((fun _ : Fin (n 0) × CMFieldPropertiesLogCastSuccFinSum (Fin.tail n) => (1 : ℚ) * 1) ∘ (Fin.consEquiv fun r => Fin (n r)).symm) =
      fun _ => 1 := funext fun _ => mul_one 1
  erw [hμ] at h
  have coeffExistsEvalIdentity : ∀ x, ((KroneckerMapTraceEnd.mvPolynomialIdentity (Fin (n 0)) (y 0)).mul (sumEqSubmodule (Fin.tail n) (Fin.tail y))).supportLeUniv x = 0 := fun x => by
    refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (add_zero 0)).trans (add_zero 0)
    rintro (v | v) - <;> rfl
  have h1 := (tail_gt_sum_eq_submodule y).eval_distinct h ?_ fun _ => ((value_eq_zero_sum_eq_submodule y _).trans (coeffExistsEvalIdentity _).symm).le
  have h2 := h.eval_distinct (tail_gt_sum_eq_submodule y) ?_ fun _ => ((value_eq_zero_sum_eq_submodule y _).trans (coeffExistsEvalIdentity _).symm).ge
  · rw [le_antisymm (h1.sum_le_card F hG) (h2.sum_le_card F hG), KroneckerMapTraceEnd.mul_identity_exp_mul_refl_trans_gen]
  · rintro (u | ⟨r, u⟩) ω ω' hω
    exacts [hω (0, u) rfl, hω (r.succ, u) rfl]
  · rintro ⟨r, u⟩ ω ω' hω
    induction r using Fin.cases with
    | zero => exact hω (.inl u) rfl
    | succ r => exact hω (.inr (r, u)) rfl

theorem exp_identity_sum_eq_submodule [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → EuclideanPlane) {G : ℝ} (hG : 0 < G) :
    (sumEqSubmodule n y).ex F G = Real.exp ((∑ r, vleft (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [one_identity_sum_eq_submodule F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [tail_identity_sum_eq_submodule F n y hG, exp_identity_flat_evaluations, ih (n := Fin.tail n) (fun r => hn r.succ), Fin.sum_univ_succ, add_div, Real.exp_add,
      Fintype.card_fin]
    rfl
end units

theorem rec_elim_eq_exp (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : EuclideanPlane) (p p' : Fin q → EuclideanPlane) (c c' : ℝ) {G : ℝ}
    (hG : 0 < G) :
    (evalEqZero s (recElim n p₀' p' c') (recElim n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (vleft ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  let y : Fin q → Fin 4 → EuclideanPlane := fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]
  have hp := rec_gt_tell_ite_eq_left s (rec_elim_sum_eq_submodule (n := n) p₀' p' c') (rec_elim_sum_eq_submodule p₀ p c)
  have hu := (tail_gt_sum_eq_submodule (n := n) y).up (c' + c - s * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)))
  have coeffExistsEvalIdentity : ∀ ω x, (evalEqZero s (recElim n p₀' p' c') (recElim n p₀ p c)).supportLeUniv (recEvalEqZero s (recElimSumEqSubmodule p₀' p' c') (recElimSumEqSubmodule p₀ p c) ω) =
      ((sumEqSubmodule n y).up (c' + c - s * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)))).supportLeUniv x := fun ω x => by
    rw [rec_eq_log, rec_elim_eq_c, rec_elim_eq_c]
    exact (((add_identity_flat_evaluations _ _ x).trans (congrArg (· + _) (value_eq_zero_sum_eq_submodule y x))).trans (zero_add _)).symm
  have h1 := hp.eval_distinct hu ?_ fun _ => (coeffExistsEvalIdentity _ _).le
  have h2 := hu.eval_distinct hp ?_ fun _ => (coeffExistsEvalIdentity _ _).ge
  · rw [le_antisymm (h1.sum_le_card F hG) (h2.sum_le_card F hG), KroneckerMapTraceEnd.exp_identity_eval_eq_zero, exp_identity_sum_eq_submodule F hn y hG, ← Real.exp_add, ← add_div,
      log_identity_sum_eq_submodule hn]
    simp only [sub_mul, sum_sub_distrib, mul_sum, y]
    congr 2
    ring
  · rintro ⟨r, u⟩ ω ω' hω
    fin_cases u
    exacts [congrFun (hω (.inr none) rfl) r, hω (.inr (some r)) rfl, congrFun (hω (.inl none) rfl) r,
      hω (.inl (some r)) rfl]
  · rintro ((_ | r) | _ | r) ω ω' hω
    exacts [funext fun r => hω (r, 2) rfl, hω (r, 3) rfl, funext fun r => hω (r, 0) rfl, hω (r, 1) rfl]

theorem adjoin_identity_bound_sum_eq_submodule {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane)
    (p p' : ι → Fin q → EuclideanPlane) (c c' : ι → ℝ) (t t' : κ → Fin q → EuclideanPlane) (d d' : κ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (adjoinIdentity s (fun k => recElim n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => recElim n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (adjoinIdentity s (fun k => recElim n p₀ (t k) (d k)) (fun i => recElim n p₀ (p i) (c i)) m).ex F G ^ (1 - θ) *
        (adjoinIdentity s (fun k => recElim n p₀ (t' k) (d' k)) (fun i => recElim n p₀ (p' i) (c' i)) m).ex F G ^ θ := by
  let P := adjoinIdentity s (fun k => recElim n p₀ (t k) (d k)) (fun i => recElim n p₀ (p i) (c i)) m
  let P' := adjoinIdentity s (fun k => recElim n p₀ (t' k) (d' k)) (fun i => recElim n p₀ (p' i) (c' i)) m
  let adjoinIdentityRecElim := adjoinIdentity s (fun k => recElim n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
    (fun i => recElim n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m
  let y' : P.V → EuclideanPlane := P'.y
  let w' : ∀ v, P.X v → ℝ := P'.wt
  have hMatrixGtSumEqSubmodule : ∀ x : EuclideanPlane, x = (1 - θ) • x + θ • x := fun x => by module
  have hy : adjoinIdentityRecElim.y = (1 - θ) • P.y + θ • y' := by
    funext v
    rcases v with (_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩
    · exact hMatrixGtSumEqSubmodule _
    · exact hMatrixGtSumEqSubmodule _
    · change (1 - θ) • t k r + θ • t' k r + !₂[0, s] = (1 - θ) • (t k r + !₂[0, s]) + θ • (t' k r + !₂[0, s])
      module
    · exact hMatrixGtSumEqSubmodule _
    · exact hMatrixGtSumEqSubmodule _
    · rfl
  have hzeroImpl : ∀ {X : Type} (o : Option X), o.elim (0 : ℝ) (fun _ => 0) =
      (1 - θ) * o.elim (0 : ℝ) (fun _ => 0) + θ * o.elim (0 : ℝ) fun _ => 0 := by
    rintro X (_ | x) <;> simp
  have hw : adjoinIdentityRecElim.wt = (1 - θ) • P.wt + θ • w' := by
    funext v x
    rcases v with (_ | ⟨k, l⟩) | _ | ⟨i, l⟩
    exacts [rfl, hzeroImpl x, rfl, hzeroImpl x]
  have h0 : adjoinIdentityRecElim.finsuppStrictBound = (1 - θ) * P.finsuppStrictBound + θ * P.finsuppStrictBound := by
    change P.finsuppStrictBound = _
    ring
  have h := KroneckerMapTraceEnd.add_le_pow_exp_mul_refl_trans_gen F P P.y y' P.wt w' P.finsuppStrictBound P.finsuppStrictBound hθ hG
  rw [← hy, ← hw, ← h0] at h
  exact h

end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
