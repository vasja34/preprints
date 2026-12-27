-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.ExpNonnegRangeCons

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
open Flat (vleft)

theorem value_pos_tag_condition (j : ℕ) : 0 < derivMemW j := Real.sqrt_pos.2 (by positivity)

theorem pow_identity_tag_condition (j : ℕ) : derivMemW j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_at_top_tag_condition : Tendsto derivMemW atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact Real.sqrt_zero ▸ h.sqrt

def existsMvPolynomialAeval (j : ℕ) : ℝ := √(derivMemW j)

theorem value_pos_flat_evaluations (j : ℕ) : 0 < existsMvPolynomialAeval j := Real.sqrt_pos.2 (value_pos_tag_condition j)

theorem tendsto_at_top_flat_evaluations : Tendsto existsMvPolynomialAeval atTop (𝓝 0) := Real.sqrt_zero ▸ tendsto_at_top_tag_condition.sqrt

theorem mul_bound_in_proof_tag_condition (x : ℝ) : ∀ᶠ j in atTop, -existsMvPolynomialAeval j ≤ x * derivMemW j := by
  have h : Tendsto (fun j => x * existsMvPolynomialAeval j) atTop (𝓝 0) := by simpa using tendsto_at_top_flat_evaluations.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : existsMvPolynomialAeval j * existsMvPolynomialAeval j = derivMemW j := Real.mul_self_sqrt (value_pos_tag_condition j).le
  rw [← hsq, ← mul_assoc, ← neg_one_mul (existsMvPolynomialAeval j)]
  exact mul_le_mul_of_nonneg_right hj (value_pos_flat_evaluations j).le

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

def tagTagCondition (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * derivMemW j

def natDegreeNeEval (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := derivMemW j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

def logCardTagCondition (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : MvPolynomialMatrix (CMFieldPropertiesLogCastSuccFinSum (n j)) :=
  recElim (n j) (mvPolynomialPolynomial (existsMvPolynomialAeval j)) (axImpl (tagTagCondition e j ξ)) (-natDegreeNeEval n e j ξ - existsMvPolynomialAeval j / 2 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum (n j))))

theorem log_card_eq_log_tag_condition (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) (h : ℝ) : (logCardTagCondition n e ξ j).up h =
    recElim (n j) (mvPolynomialPolynomial (existsMvPolynomialAeval j)) (axImpl (tagTagCondition e j ξ))
      (-natDegreeNeEval n e j ξ + h - existsMvPolynomialAeval j / 2 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum (n j)))) :=
  congrArg (recElim (n j) (mvPolynomialPolynomial (existsMvPolynomialAeval j)) (axImpl (tagTagCondition e j ξ))) (sub_add_eq_add_sub _ _ _)

theorem at_top_log_card : TendstoIdealMembershipCondition atTop (logCardTagCondition n e) := fun ξ => by
  have hnorm : ∀ x : ℝ, ‖(!₂[x, 0] : EuclideanPlane)‖ = |x| := fun x => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hlim : Tendsto (fun j => existsMvPolynomialAeval j + (∑ r, |ξ r / √(e r)|) * derivMemW j) atTop (𝓝 0) := by
    simpa using tendsto_at_top_flat_evaluations.add (tendsto_at_top_tag_condition.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => MvPolynomialMatrix.value_nonneg_planar_tensor_families _) (fun j => ?_) hlim
  have : Nonempty (logCardTagCondition n e ξ j).L := ⟨none⟩
  have hsum : 0 ≤ (∑ r, |ξ r / √(e r)|) * derivMemW j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (value_pos_tag_condition j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (hnorm _).trans_le ?_
    rw [abs_neg, abs_of_pos (value_pos_flat_evaluations j)]
    linarith
  · refine (hnorm _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (value_pos_tag_condition j).le
    rw [tagTagCondition, abs_mul, abs_of_pos (value_pos_tag_condition j)]
    linarith [value_pos_flat_evaluations j]

theorem add_identity_finite_index_in_proof (j : ℕ) (ξ finiteIndexInProof : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    axImpl (tagTagCondition e j ((1 - θ) • ξ + θ • finiteIndexInProof)) = (1 - θ) • axImpl (tagTagCondition e j ξ) + θ • axImpl (tagTagCondition e j finiteIndexInProof) := by
  funext r
  ext i
  fin_cases i
  · simp [axImpl, tagTagCondition]
    ring
  · simp [axImpl]

theorem add_identity_tag_condition (j : ℕ) (ξ finiteIndexInProof : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    natDegreeNeEval n e j ((1 - θ) • ξ + θ • finiteIndexInProof) = (1 - θ) * natDegreeNeEval n e j ξ + θ * natDegreeNeEval n e j finiteIndexInProof := by
  simp only [natDegreeNeEval, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring

theorem log_card_identity_tag_condition (j : ℕ) (ξ finiteIndexInProof : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (logCardTagCondition n e ((1 - θ) • ξ + θ • finiteIndexInProof) j).up ((1 - θ) * h + θ * h') =
      recElim (n j) (mvPolynomialPolynomial (existsMvPolynomialAeval j)) ((1 - θ) • axImpl (tagTagCondition e j ξ) + θ • axImpl (tagTagCondition e j finiteIndexInProof))
        ((1 - θ) * ((logCardTagCondition n e ξ j).up h).finsuppStrictBound + θ * ((logCardTagCondition n e finiteIndexInProof j).up h').finsuppStrictBound) := by
  rw [log_card_eq_log_tag_condition, log_card_eq_log_tag_condition, log_card_eq_log_tag_condition, add_identity_finite_index_in_proof, add_identity_tag_condition]
  congr 1
  simp only [recElim]
  ring

def TagConditionFlatEvaluations (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem tag_in_proof_tag_condition (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : TagConditionFlatEvaluations θ a a a :=
  Tag.ext (by module) (by ring)

theorem pow_bound_in_proof_tag_condition {𝒰 : Filter ℕ} [𝒰.NeBot] {r : CardMonoCondition _ _} (hr : TagMatrixConditionKroneckerTrace F 𝒰 1 (logCardTagCondition n e) (logCardTagCondition n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' hMulLeMulOfNonnegLeftIdentityTagCondition : κ → Tag _} {a a' hSubalgebraEqAevalIdentity : ι → Tag _} (hb : ∀ k, TagConditionFlatEvaluations θ (b k) (b' k) (hMulLeMulOfNonnegLeftIdentityTagCondition k))
    (ha : ∀ i, TagConditionFlatEvaluations θ (a i) (a' i) (hSubalgebraEqAevalIdentity i)) :
    (r.N hMulLeMulOfNonnegLeftIdentityTagCondition hSubalgebraEqAevalIdentity m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr hMulLeMulOfNonnegLeftIdentityTagCondition hSubalgebraEqAevalIdentity m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have mulLeAdd := funext fun k => (congrArg₂ (fun ζ h => (logCardTagCondition n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1 * (hMulLeMulOfNonnegLeftIdentityTagCondition k).h) = (1 - θ) * -(1 * (b k).h) + θ * -(1 * (b' k).h) by rw [hb k]; ring)).trans
    (log_card_identity_tag_condition n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (logCardTagCondition n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1 * (hSubalgebraEqAevalIdentity i).h = (1 - θ) * (1 * (a i).h) + θ * (1 * (a' i).h) by rw [ha i]; ring)).trans
    (log_card_identity_tag_condition n e j _ _ _ _ θ)
  rw [mulLeAdd, hcol]
  exact adjoin_identity_bound_sum_eq_submodule F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem at_top_in_proof : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  refine eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => ?_
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at hj

omit he in
theorem tendsto_gt_log_tag_condition (r : Fin q) (d : ℝ) :
    Tendsto (fun j => (√(1 ^ 2 + (d * derivMemW j) ^ 2) - 1) / 2 * Real.log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have oneLeExpExp : Tendsto (fun j => √(1 ^ 2 + (d * derivMemW j) ^ 2) + 1) atTop (𝓝 2) := by
    have h := ((((tendsto_at_top_tag_condition.const_mul d).pow 2).const_add (1 ^ 2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d ^ 2)).div oneLeExpExp two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * derivMemW j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * derivMemW j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * derivMemW j) ^ 2) = s at hsq
  rw [mul_pow, pow_identity_tag_condition] at hsq
  linear_combination (-Real.log (n j r) / 2) * hsq

theorem tendsto_gt_log_card (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (evalEqZero 1 (logCardTagCondition n e ζ j) (logCardTagCondition n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => tendsto_gt_log_tag_condition hn r (ξ r / √(e r) - ζ r / √(e r))
  have hvalImpl : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [hvalImpl] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [at_top_in_proof he hn, eventually_all.2 fun r => mul_bound_in_proof_tag_condition (ξ r / √(e r)),
    eventually_all.2 fun r => mul_bound_in_proof_tag_condition (ζ r / √(e r))] with j hpos hξ hζ
  have hupImpl : ∀ x : ℝ, (!₂[x, 0] : EuclideanPlane) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have hVleftIdentityTagCondition : ∀ r, vleft ![mvPolynomialPolynomial (existsMvPolynomialAeval j), axImpl (tagTagCondition e j ξ) r, mvPolynomialPolynomial (existsMvPolynomialAeval j) + !₂[0, 1], axImpl (tagTagCondition e j ζ) r + !₂[0, 1]] =
      (tagTagCondition e j ξ r + tagTagCondition e j ζ r + 2 * existsMvPolynomialAeval j + 1 +
        √(1 ^ 2 + ((ξ r / √(e r) - ζ r / √(e r)) * derivMemW j) ^ 2)) / 2 := fun r => by
    rw [mvPolynomialPolynomial, axImpl, axImpl, hupImpl, hupImpl, tagTagCondition, tagTagCondition, vleft_eq_pow (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [logCardTagCondition, logCardTagCondition, rec_elim_eq_exp F hpos _ _ _ _ _ _ _ one_pos, Function.comp_apply, div_one, log_identity_sum_eq_submodule hpos]
  simp only [hVleftIdentityTagCondition, natDegreeNeEval, tagTagCondition, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)

theorem tendsto_gt_tag {𝒰 : Filter ℕ} (h𝒰 : 𝒰 ≤ atTop) {r : CardMonoCondition _ _} (hr : TagMatrixConditionKroneckerTrace F 𝒰 1 (logCardTagCondition n e) (logCardTagCondition n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (adjoinIdentity 1 (fun k => (hend (n j) j (b k).c).up (-(b k).h))
      (fun i => (hend (n j) j (a i).c).up (a i).h) m).ex F 1) 𝒰
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have hend : ∀ (ξ : Fin q → ℝ) j h, (logCardTagCondition n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      recElim (n j) (mvPolynomialPolynomial (existsMvPolynomialAeval j)) (axImpl fun i => ξ i * derivMemW j) (-(derivMemW j / 2 * ∑ i, ξ i * Real.log (n j i)) + h -
        existsMvPolynomialAeval j / 2 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum (n j)))) := fun ξ j h => by
    have hcancelImpl : ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [log_card_eq_log_tag_condition]
    unfold tagTagCondition natDegreeNeEval
    simp only [hcancelImpl]
  simp only [one_mul, Function.comp_apply, Tag.map, hend] at hL
  have hLogNonnegTagCondition : Tendsto (fun j => Real.exp (-(existsMvPolynomialAeval j * (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) 𝒰 (𝓝 1) := by
    have h := ((tendsto_at_top_flat_evaluations.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    rw [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left h𝒰
  have hleft := ((at_top_in_proof he hn).filter_mono h𝒰).mono fun j hj =>
    haveI : Nonempty (CMFieldPropertiesLogCastSuccFinSum (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    log_card_exp_nonneg_range_cons F (n := n j) m (fun k i => (b k).c i * derivMemW j)
      (fun k => -(derivMemW j / 2 * ∑ i, (b k).c i * Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i * derivMemW j)
      (fun k => -(derivMemW j / 2 * ∑ i, (a k).c i * Real.log (n j i)) + (a k).h) (value_pos_flat_evaluations j)
      (fun k i => mul_nonneg (hb k i) (value_pos_tag_condition j).le) fun k i => mul_nonneg (ha k i) (value_pos_tag_condition j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul hLogNonnegTagCondition) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)

end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
