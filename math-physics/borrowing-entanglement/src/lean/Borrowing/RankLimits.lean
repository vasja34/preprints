module

public import Borrowing.Rank
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-! The finite family of copy counts stays fixed. The number of columns may vary. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology

theorem copies_limit (m : ℕ) [NeZero m] :
    Tendsto (fun n : ℕ => log (n+1 : ℕ)*copiesCost (sine (n+1)) m) atTop (𝓝 (π*log m)) := by
  simpa only [copiesCost,uniform_entropy] using (borrowing_limits (uniform m)).2

variable {ι : Type*} [Fintype ι] [Nonempty ι] {q : ι → ℕ} [∀ i, NeZero (q i)]
  {j : ι}

theorem group_limit (hj : ∀ i, q i ≤ q j) :
    Tendsto (fun n : ℕ => log (n+1 : ℕ)*groupDistance q (sine (n+1))) atTop (𝓝 (π*log (q j))) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    filter_upwards [(copies_limit (q j)).eventually (eventually_gt_nhds hx)] with n hn
    exact hn.trans_le (mul_le_mul_of_nonneg_left (copies_le_group q _ j) (log_natCast_nonneg _))
  · intro x hx
    have ha : ∀ᶠ n : ℕ in atTop, ∀ i, log (n+1 : ℕ)*copiesCost (sine (n+1)) (q i) < x := by
      rw [eventually_all]
      intro i
      have hp : (0:ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have hi := log_le_log hp (show (q i:ℝ) ≤ q j by exact_mod_cast hj i)
      exact (copies_limit (q i)).eventually
        (eventually_lt_nhds ((mul_le_mul_of_nonneg_left hi pi_pos.le).trans_lt hx))
    filter_upwards [ha] with n hn
    obtain ⟨i,_,he⟩ := exists_mem_eq_sup' (s:=univ) univ_nonempty
      (fun i => copiesCost (sine (n+1)) (q i))
    rw [groupDistance,he]
    exact hn i

theorem distance_limit (hj : ∀ i, q i ≤ q j) :
    Tendsto (fun n : ℕ => groupDistance q (sine (n+1))) atTop (𝓝 0) := by
  apply ((group_limit hj).div_atTop log_rank_limit).congr'
  filter_upwards [log_rank_limit.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel_left₀ _ (ne_of_gt hn)

theorem arcsin_sinc {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2) :
    d/2/sinc (arcsin (d/2)) = arcsin (d/2) := by
  have ha : 0 ≤ arcsin (d/2) := arcsin_nonneg.mpr (by positivity)
  have ht : |arcsin (d/2)| < π := by
    rw [abs_of_nonneg ha]
    linarith [arcsin_le_pi_div_two (d/2),pi_pos]
  rw [div_eq_iff (sinc_pos ht).ne']
  have he := sin_arcsin (show -1 ≤ d/2 by linarith) (show d/2 ≤ 1 by linarith)
  by_cases hz : arcsin (d/2) = 0
  · rw [hz,sin_zero] at he
    rw [hz,zero_mul,he]
  rw [sinc_of_ne_zero hz, mul_div_cancel₀ _ hz,he]

theorem certificate_limit (hj : ∀ i, q i ≤ q j) (s : ℕ) :
    Tendsto (fun n : ℕ => log (n+1 : ℕ)*certificate s (groupDistance q (sine (n+1))))
      atTop (𝓝 (s/2*log (q j))) := by
  have hf := (continuous_sinc.comp continuous_arcsin).continuousAt.tendsto.comp
    ((distance_limit hj).div_const 2)
  simp only [Function.comp_apply,zero_div,arcsin_zero,sinc_zero] at hf
  have hg := (((group_limit hj).div_const 2).div hf one_ne_zero).const_mul ((s:ℝ)/π)
  have hp := pi_pos
  rw [show (s:ℝ)/π*(π*log (q j)/2/1) = s/2*log (q j) by field_simp] at hg
  apply hg.congr
  intro n
  obtain ⟨hd,hd'⟩ := group_range q (sine (n+1))
  simp only [Pi.div_apply,Function.comp_apply,certificate]
  conv_rhs => rw [← arcsin_sinc hd hd']
  ring

theorem rank_limsup (hj : ∀ i, q i ≤ q j) (s : ℕ) {R : ℕ → ℝ}
    (hr : ∀ n, |R n| ≤ certificate s (groupDistance q (sine (n+1)))) :
    limsup (fun n : ℕ => log (n+1 : ℕ)*|R n|) atTop ≤ s/2*log (q j) := by
  have h := certificate_limit hj s
  exact (limsup_le_limsup (Eventually.of_forall (fun n =>
    mul_le_mul_of_nonneg_left (hr n) (log_natCast_nonneg (n+1))))
    (isCoboundedUnder_le_of_le _ (fun _ => mul_nonneg (log_natCast_nonneg _) (abs_nonneg _)))
    h.isBoundedUnder_le).trans_eq h.limsup_eq

theorem growing_columns (hj : ∀ i, q i ≤ q j) (s : ℕ → ℕ)
    (hs : Tendsto (fun n : ℕ => (s n : ℝ)/log (n+1 : ℕ)) atTop (𝓝 0))
    {R : ℕ → ℝ} (hr : ∀ n, |R n| ≤ certificate (s n) (groupDistance q (sine (n+1)))) :
    Tendsto R atTop (𝓝 0) := by
  have h := hs.mul (certificate_limit hj 1)
  rw [zero_mul] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [log_rank_limit.eventually (eventually_gt_atTop 0)] with n hn
  rw [sub_zero,Real.norm_eq_abs]
  apply (hr n).trans
  have h1 : 0 < log (n+1 : ℕ) := hn
  simp only [certificate,Nat.cast_one]
  exact le_of_eq (by field_simp)

end Borrowing
