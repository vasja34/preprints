module

public import Borrowing.PhaseLocation

@[expose] public section

/-! Test every bounded continuous function on the full unscaled real line. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {n m : ℕ} {b ε δ B : ℝ} {f : ℝ → ℝ}

def logMassAverage (w : Catalyst n) (f : ℝ → ℝ) :=
  mean w (fun x => f (x/log n))

theorem move_location (hf : ∀ x, |f x| ≤ B)
    (hδ : ∀ x ∈ Set.Icc (0:ℝ) 2, ∀ y ∈ Set.Icc (0:ℝ) 2, |x-y| < δ → |f x-f y| < ε)
    (hε : 0 < ε) (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n) (hd : 2/b < δ)
    (w : Catalyst n) :
    |mean w (f ∘ location b)-logMassAverage w f| ≤ ε + 96*B/b := by
  unfold logMassAverage mean
  rw [← sum_sub_distrib,← hl]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g:=fun i => w i^2*ε+(96*B/b)/n) (fun i _ => ?_)).trans ?_
  · rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (w i))]
    exact cell_estimate hf hδ hε hb hn hl hd (sq_nonneg _) (info_pos w.unit i)
  rw [sum_add_distrib,← sum_mul,w.unit,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem approximate_location (w : Catalyst n) (hb : 4 ≤ b) (q : Polynomial ℝ)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, |radial q x - f x| < ε) :
    |mean w (phasePolynomial q b)-mean w (f ∘ location b)| ≤ ε := by
  unfold mean
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g:=fun i => w i^2*ε) (fun i _ => ?_)).trans ?_
  · rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (w i)),phasePolynomial,location_eq hb]
    exact mul_le_mul_of_nonneg_left (h _ (location_range hb (info_pos w.unit i))).le (sq_nonneg _)
  rw [← sum_mul,w.unit,one_mul]

theorem weak_log_mass {r p : Spectrum m} (w : Sequence) (hg : 0 < gap r p)
    (h : optimalAt w r p) (f : ℝ → ℝ) (hf : Continuous f) (hB : ∃ B, ∀ x, |f x| ≤ B) :
    Tendsto (fun n => logMassAverage (w n) f) atTop
      (𝓝 (∫ x in (0:ℝ)..1, 2*sin (π*x)^2*f x)) := by
  obtain ⟨B,hB⟩ := hB
  change Tendsto _ _ (𝓝 (integralLaw f))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/6 := by positivity
  obtain ⟨q,hq⟩ := near_radial hf he
  have hi := integral_law_bound (radial_continuous _) hf _ (fun x hx => (hq x hx).le)
  have hU := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hU _ he
  simp only [Real.dist_eq] at hu
  have hv (c : ℝ) : Tendsto (fun n : ℕ => c/margin (n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop margin_limit
  filter_upwards [margin_limit.eventually (eventually_ge_atTop 4),
    (hv 2).eventually (gt_mem_nhds hδ), (hv (96*B)).eventually (gt_mem_nhds he),
    Metric.tendsto_nhds.mp (polynomial_limits hg h q) _ he] with n hb hd ht hp
  have hm := move_location hB hu he hb (Nat.succ_pos _) (margin_sq _) hd (w n)
  have ha := approximate_location (w n) hb q hq
  rw [Real.dist_eq] at hp ⊢
  apply abs_lt.mpr
  constructor <;> linarith only [(abs_lt.mp hp).1,(abs_lt.mp hp).2,
    (abs_le.mp hm).1,(abs_le.mp hm).2,(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hi).1,(abs_le.mp hi).2,ht,hε]

end Borrowing
