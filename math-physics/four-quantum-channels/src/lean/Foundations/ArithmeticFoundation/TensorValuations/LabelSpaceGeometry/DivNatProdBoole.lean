-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.ComapSubmodule

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks.AlgImpl
variable {g k : ℕ} {Q : Type}

def algDivNatProdBoole (i : Fin 2) (a n : Fin g) : LamDenseIsDenseLamData g := fun t => if t = i then a else n

theorem succ_identity_div_nat_prod_boole (i : Fin 2) (a n : Fin g) (b : Bool) :
    succCastSucc (algDivNatProdBoole i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have hi : i.rev ≠ i := by revert i; decide
  simp [succCastSucc, algDivNatProdBoole, hi]

theorem v_identity_div_nat_prod_boole (v : MeasureProdCondition g) : ∃ s l, succCastSucc s l = v := by
  obtain ⟨i, a, n⟩ := v
  induction a using Fin.lastCases with
  | cast a => exact ⟨algDivNatProdBoole i a n, (i, false), by simp [succ_identity_div_nat_prod_boole]⟩
  | last =>
    obtain _ | g := g
    · exact n.elim0
    · exact ⟨algDivNatProdBoole i (Fin.last g) n, (i, true), by simp [succ_identity_div_nat_prod_boole]⟩

theorem iff_succ_succ_identity (e : MeasureProdCondition g → Q) :
    (∀ s i, e (succCastSucc s (i, true)) = e (succCastSucc s (i, false))) ↔ ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  constructor
  · intro h i a n
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      have := h (algDivNatProdBoole i a n) i
      simp only [succ_identity_div_nat_prod_boole, ite_true, Bool.false_eq_true, ite_false] at this
      exact this.trans ih
  · intro h s i
    exact (h _ _ _).trans (h _ _ _).symm

variable [Fintype Q] [DecidableEq Q]

theorem cut_and_interior_coordinates_eq_eval : algebraMapIdentitySumProductFormulas (fun _ : LamDenseIsDenseLamData g => cutAndInteriorCoordinates Q) = evalIdentityCutAndInteriorCoordinates g Q := by
  funext x
  have htermImpl : ∀ e : MeasureProdCondition g → Q,
      (if ∀ p, e (lastInProof p) = x p then ∏ s : LamDenseIsDenseLamData g, cutAndInteriorCoordinates Q (fun l => e (succCastSucc s l)) else 0) =
        if e = fun v => x (v.1, false, v.2.2) then evalIdentityCutAndInteriorCoordinates g Q x else 0 := by
    intro e
    simp only [cutAndInteriorCoordinates, Fintype.prod_boole, iff_succ_succ_identity, evalIdentityCutAndInteriorCoordinates, ← ite_and]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨hp, hc⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun v => (hc v.1 v.2.1 v.2.2).trans (h0 _ _), fun i n => ?_⟩
      exact (hp (i, true, n)).symm.trans ((hc _ _ _).trans (h0 _ _))
    · rintro ⟨rfl, hx⟩
      refine ⟨?_, fun _ _ _ => rfl⟩
      rintro ⟨i, _ | _, n⟩
      · rfl
      · exact (hx i n).symm
  simp only [algebraMapIdentitySumProductFormulas, htermImpl, sum_ite_eq', mem_univ, ite_true]

theorem alg_polynomial_gt {ι : Type} [Fintype ι] [DecidableEq ι] (B : LamDenseIsDenseLamData g → ι → (WeierstrassCurveSubmodule → Q) → ℚ) :
    algebraMapIdentitySumProductFormulas (fun s => ∑ i, B s i) = ∑ i : LamDenseIsDenseLamData g → ι, algebraMapIdentitySumProductFormulas fun s => B s (i s) := by
  funext x
  simp only [algebraMapIdentitySumProductFormulas, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem value_eq_zero_div_nat_prod_boole {B : LamDenseIsDenseLamData g → (WeierstrassCurveSubmodule → Q) → ℚ} {s : LamDenseIsDenseLamData g} (h : B s = 0) : algebraMapIdentitySumProductFormulas B = 0 := by
  funext x
  refine sum_eq_zero fun e _ => ?_
  rw [prod_eq_zero (mem_univ s) (by rw [h]; rfl), ite_self]

theorem ite_true_not_forall_gt (c : LamDenseIsDenseLamData g → Prop) [DecidablePred c] (B : LamDenseIsDenseLamData g → (WeierstrassCurveSubmodule → Q) → ℚ) :
    algebraMapIdentitySumProductFormulas (fun s => if c s then B s else 0) = if ∀ s, c s then algebraMapIdentitySumProductFormulas B else 0 := by
  split_ifs with h
  · simp only [h, ite_true]
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact value_eq_zero_div_nat_prod_boole (s := s) (by simp [hs])

theorem sum_bound_exists_top_gt (B : LamDenseIsDenseLamData g → (WeierstrassCurveSubmodule → Q) → ℚ) (x) : |(algebraMapIdentitySumProductFormulas B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  have hinj : Function.Injective fun (e : MeasureProdCondition g → Q) (s : LamDenseIsDenseLamData g) (l : WeierstrassCurveSubmodule) => e (succCastSucc s l) := by
    intro e e' h
    funext v
    obtain ⟨s, l, rfl⟩ := v_identity_div_nat_prod_boole v
    exact congrFun (congrFun h s) l
  calc |(algebraMapIdentitySumProductFormulas B x : ℝ)| ≤ ∑ e : MeasureProdCondition g → Q, ∏ s, |(B s (fun l => e (succCastSucc s l)) : ℝ)| := by
        rw [algebraMapIdentitySumProductFormulas, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, abs_prod]
        · rw [Rat.cast_zero, abs_zero]; positivity
    _ ≤ ∑ z : LamDenseIsDenseLamData g → WeierstrassCurveSubmodule → Q, ∏ s, |(B s (z s) : ℝ)| := by
        rw [← sum_image (f := fun z : LamDenseIsDenseLamData g → WeierstrassCurveSubmodule → Q => ∏ s, |(B s (z s) : ℝ)|) hinj.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ∏ s, ∑ z, |(B s z : ℝ)| := (Fintype.prod_sum fun s z => |(B s z : ℝ)|).symm

theorem push_gt_div_nat_prod_boole (B : LamDenseIsDenseLamData g → (WeierstrassCurveSubmodule → Q) → ℚ) :
    MaxCondition (push lastInProof (algebraMapIdentitySumProductFormulas B)) (integralInProof fun s => push (succCastSucc s) (B s)) := by
  refine ⟨fun v x y => ∑ q : Q, if y = fun _ _ => q then (if ∀ p, lastInProof p = v → q = x p then 1 else 0) else 0,
    fun x => ?_⟩
  push_cast
  rw [sum_identity_integral_identity fun (v : MeasureProdCondition g) (q : Q) (x : MvPolynomialMatrix g → Q) (y : LamDenseIsDenseLamData g → WeierstrassCurveSubmodule → Q) =>
    if y = fun _ _ => q then (if ∀ p, lastInProof p = v → q = x p then (1 : ℚ) else 0) else 0]
  simp only [push, algebraMapIdentitySumProductFormulas, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (prod_identity_labelled_tensors (Y := fun _ => LamDenseIsDenseLamData g → WeierstrassCurveSubmodule → Q)
    (fun (v : MeasureProdCondition g) (x : MvPolynomialMatrix g → Q) => if ∀ p, lastInProof p = v → e v = x p then (1 : ℚ) else 0)
    (fun v _ _ _ => e v) _ x).symm
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => hp ▸ h p, fun h p => h _ p rfl⟩ rfl rfl

theorem polynomial_bound_exists_top_gt {P : Type} (F : TensorValuation P) (B : LamDenseIsDenseLamData g → (WeierstrassCurveSubmodule → Q) → ℚ) (Φ : MeasureProdCondition g → P) :
    F.val (labelledTensor (algebraMapIdentitySumProductFormulas B) (Φ ∘ lastInProof)) ≤ ∑ s, F.val (labelledTensor (B s) (Φ ∘ succCastSucc s)) := by
  by_cases h : ∀ s, B s ≠ 0
  · rw [← F.push']
    refine (F.finrank_bound (push_gt_div_nat_prod_boole B).finrank_bound Φ).trans_eq ?_
    rw [F.integral_in_proof _ fun s => push_ne_zero (h s) _]
    exact sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall.1 h
    rw [value_eq_zero_div_nat_prod_boole (not_not.1 hs), F.zero]
    exact sum_nonneg fun s _ => F.value_nonneg_labelled_tensor _

omit [Fintype Q] in
theorem eval_identity_identity_div_nat_prod_boole (n : ℕ) (x : MvPolynomialMatrix g → Fin n → Q) :
    tensorPower n (evalIdentityCutAndInteriorCoordinates g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [tensorPower, evalIdentityCutAndInteriorCoordinates, Fintype.prod_boole]
  congr

omit [Fintype Q] in
theorem exists_top_gt [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : MvPolynomialMatrix (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : MvPolynomialMatrix a → Fin n → Q,
      tensorPower n (evalIdentityCutAndInteriorCoordinates a Q) x = tensorPower j (evalIdentityCutAndInteriorCoordinates (a * h) (Fin k → Q)) fun e => r e (x (existsTop e)) := by
  obtain ⟨ι⟩ : Nonempty (Fin n ↪ Fin h × Fin j × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_right_comm, mul_assoc, mul_comm j k] using hn)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  refine ⟨fun e u j' k' => Function.extend ι u (fun _ => q₀) (e.2.2.modNat, j', k'), fun x => ?_⟩
  rw [eval_identity_identity_div_nat_prod_boole, eval_identity_identity_div_nat_prod_boole]
  refine if_congr ⟨fun H j' d l => ?_, fun H i d l => ?_⟩ rfl rfl
  · simp only [existsTop]
    rw [show x (d, true, l.divNat) = x (d, false, l.divNat) from funext fun i => H i d _]
  · have := congrFun (H (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have hd : (finProdFinEquiv (l, (ι i).1)).divNat = l :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    have hm : (finProdFinEquiv (l, (ι i).1)).modNat = (ι i).1 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    simpa only [existsTop, hd, hm, Prod.mk.eta, ι.injective.extend_apply] using this

end GridTensorNetworks.AlgImpl

end ArithmeticProofFramework
