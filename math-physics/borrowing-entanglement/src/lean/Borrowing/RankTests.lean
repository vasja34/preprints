module

public import Borrowing.WeightedStep
public import Borrowing.WeakLaw

@[expose] public section

/-! The weak log-mass statement transfers to bounded Lipschitz tests on log rank. -/
noncomputable section
namespace Borrowing
open Real Set MeasureTheory Filter Finset Topology
variable {n : ℕ} {f : ℝ → ℝ} {B C : ℝ}

theorem rank_test_cell (w : Catalyst n) (hw : Antitone w) (hl : 0 < log n)
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hc : 0 ≤ C)
    (hd : ∀ x y, |f x-f y| ≤ C*|x-y|) (i : Fin n) :
    |w i^2*(∫ t in rankCell i, f (log t/log n)) - w i^2*f (info (w i)/log n)| ≤
    C/log n * (w i^2*(info (w i)-log (slot i)+1)) := by
  by_cases hi : w i = 0
  · simp [hi]
  let X := info (w i)
  let D := fun t => f (log t/log n) - f (X/log n)
  have hp : 0 ≤ C/log n := div_nonneg hc hl.le
  have he : IntegrableOn (fun _ => f (X/log n)) (rankCell i) := by
    unfold rankCell; exact integrableOn_const
  have hu := cell_test_integrable hf hb (log n) i
  have hD : IntegrableOn D (rankCell i) := hu.sub he
  have hX : IntegrableOn (fun _ => X) (rankCell i) := by unfold rankCell; exact integrableOn_const
  have hx : IntegrableOn (fun t => X-log t) (rankCell i) := hX.sub (integrable_cell_log i)
  have h1 : |∫ t in rankCell i, D t| ≤ (C/log n)*(X-log (slot i)+1) := by
    have hm := norm_integral_le_integral_norm (μ:=volume.restrict (rankCell i)) D
    rw [norm_eq_abs] at hm
    apply hm.trans
    apply (setIntegral_mono_on hD.norm (hx.const_mul (C/log n)) (cell_measurable _) ?_).trans
    · rw [integral_const_mul,integral_sub hX (integrable_cell_log i),setIntegral_const,
        volume_cell,one_smul]
      exact mul_le_mul_of_nonneg_left (by linarith only [mean_cell_log i]) hp
    intro t ht
    have ht' : 0 < t := (Nat.cast_nonneg (α:=ℝ) i.val).trans_lt ht.1
    have hs : log t ≤ X := (log_le_log ht' ht.2).trans (slot_information w hw i hi)
    rw [norm_eq_abs]
    unfold D
    apply (hd _ _).trans
    rw [← sub_div,abs_div,abs_of_pos hl,abs_of_nonpos (sub_nonpos.mpr hs),neg_sub]
    exact le_of_eq (by ring)
  unfold D at h1
  rw [integral_sub hu he,setIntegral_const,volume_cell,one_smul] at h1
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (w i))]
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (mul_left_comm _ _ _)

theorem rank_test_bound (w : Catalyst n) (hw : Antitone w) (hl : 0 < log n)
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hc : 0 ≤ C)
    (hd : ∀ x y, |f x-f y| ≤ C*|x-y|) :
    |(∫ x, scaledRank w x*f x)-logMassAverage w f| ≤
      C/log n * (1+log (1+log n)) := by
  rw [weighted_rank w hl hf hb,logMassAverage,mean,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i _ => rank_test_cell w hw hl hf hb hc hd i).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (weighted_slots w) (div_nonneg hc hl.le)


theorem tiny_log {L : ℝ} (hl : 1 ≤ L) :
    1+log (1+L) ≤ 3*√L := by
  have hp : 0 < L := by linarith
  have hm : 1 ≤ √L := by simpa using sqrt_le_sqrt hl
  have hh := log_le_sub_one_of_pos (sqrt_pos_of_pos (show 0 < 1+L by positivity))
  rw [log_sqrt (by positivity)] at hh
  have hu : √(1+L) ≤ 1+√L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    linarith [sq_sqrt hp.le]
  linarith

theorem rank_test_limit {w : Sequence} (hw : ∀ n, Antitone (w n))
    (h2 : Tendsto (fun n => log (n+1:ℕ)*copyError (w n) 2) atTop (𝓝 (π*log 2)))
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hc : 0 ≤ C)
    (hd : ∀ x y, |f x-f y| ≤ C*|x-y|) :
    Tendsto (fun n => ∫ x, scaledRank (w n) x*f x) atTop (𝓝 (integralLaw f)) := by
  have he : gap (purePair 2) (uniform 2) = log 2 := by
    rw [gap_pure,uniform_entropy,Nat.cast_ofNat]
  have ht : optimalAt w (purePair 2) (uniform 2) := by rw [optimalAt,he]; exact h2
  have hg : 0 < gap (purePair 2) (uniform 2) := by rw [he]; exact log_pos (by norm_num)
  have h1 := weak_log_mass w hg ht f hf ⟨B,hb⟩
  have hr : Tendsto (fun n => (∫ x, scaledRank (w n) x*f x)-logMassAverage (w n) f)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hu : Tendsto (fun n => 3*C/margin (n+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop margin_limit
    apply tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun n => norm_nonneg _)
    filter_upwards [log_rank_limit.eventually (eventually_ge_atTop 1)] with n hn
    have hp : 0 < log (n+1:ℕ) := zero_lt_one.trans_le hn
    rw [norm_eq_abs,margin]
    apply (rank_test_bound _ (hw n) hp hf hb hc hd).trans
    apply (mul_le_mul_of_nonneg_left (tiny_log hn) (div_nonneg hc hp.le)).trans
    rw [le_div_iff₀ (sqrt_pos_of_pos hp),mul_assoc,mul_assoc,← sq,sq_sqrt hp.le]
    exact le_of_eq (by field_simp)
  simpa only [sub_add_cancel,zero_add] using! hr.add h1

end Borrowing
