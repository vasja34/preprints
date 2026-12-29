module

public import HiddenDimension.Observed

@[expose] public section

namespace LastCut
open Finset Atoms FullTable FlagRanks MeasureTheory

attribute [local instance] Draw.field Draw.group Draw.space Draw.finite
variable {n k : ℕ}

noncomputable def lottery (w : Fin k → ℝ) : Measure (Fin k) :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac i

theorem lottery_prob {w : Fin k → ℝ} (p : ∀ i, 0 < w i) (s : ∑ i, w i = 1) :
    IsProbabilityMeasure (lottery w) := by
  constructor
  rw [lottery,sum_apply]
  simp only [smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (p i).le),s,ENNReal.ofReal_one]

theorem lottery_int (w v : Fin k → ℝ) : Integrable v (lottery w) := by
  unfold lottery
  rw [integrable_finsetSum_measure]
  intro i _
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem lottery_mean {w : Fin k → ℝ} (p : ∀ i, 0 < w i) (v : Fin k → ℝ) :
    ∫ s, v s ∂lottery w = ∑ i, w i * v i := by
  have h := lottery_int w v
  unfold lottery at *
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp h)]
  apply sum_congr rfl
  intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (p i).le,smul_eq_mul]

theorem exact_lottery {w : Fin k → ℝ} (p : ∀ i, 0 < w i) (s : ∑ i, w i = 1)
    {run : Fin k → Draw} (h : ∀ i, Exact n (run i).A (run i).B (run i).C) :
    Inputs (lottery w) run n := by
  have match_pair (U W : ∀ i, Submodule (run i).K (run i).V) (g : ∀ i, IsCompl (U i) (W i)) :
      Matching (lottery w) run U W := by
    refine ⟨lottery_int _ _,lottery_int _ _,lottery_int _ _,?_,?_⟩
    · rw [lottery_mean p,lottery_mean p,← sum_add_distrib]
      refine Eq.trans (sum_congr rfl ?_) s
      intro i _
      have eq : (rank (U i):ℝ) + rank (W i) = (run i).dim := by
        exact_mod_cast rank_complement (g i)
      have q : (0:ℝ) < (run i).dim := by exact_mod_cast (run i).pos
      unfold proportion
      rw [← mul_add,← add_div,eq,div_self q.ne',mul_one]
    · rw [lottery_mean p]
      apply sum_eq_zero
      intro i _
      simp [proportion,(g i).inf_eq_bot,rank]
  refine ⟨fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1,(h i).2.2.2.2.2⟩,
    match_pair _ _ (fun i => (h i).2.2.2.2.1),?_⟩
  intro j
  exact ⟨match_pair _ _ (fun i => ((h i).2.2.2.1 j (Fin.le_last j)).1),
    match_pair _ _ (fun i => ((h i).2.2.2.1 j (Fin.le_last j)).2)⟩

/-- Prices of arbitrary joint laws with all original readings fixed independently of the solver. -/
def prices (n : ℕ) (t : Sheet) : Set ℝ :=
  {q | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (run : Ω → Draw), Inputs μ run n ∧
    (∀ j k, j ≤ n → k ≤ n → Mean μ (fun ω => reading (run ω) j k) (t j k)) ∧
    MeasurableSet {ω | 2^n ≤ (run ω).dim} ∧ μ.real {ω | 2^n ≤ (run ω).dim} = q}

theorem upper_bound {t : Sheet} (f : Feasible n t) : tariff n t ∈ prices n t := by
  obtain ⟨k,m,w,A,B,C,p,s,h,r,c,_⟩ := finite_law ℚ f
  let run : Fin k → Draw := fun i =>
    Draw.mk ℚ (Space ℚ (m i)) (h i).1 (A i) (B i) (C i)
  have e : ∀ i, Exact n (run i).A (run i).B (run i).C := fun i => (h i).2
  have ms : MeasurableSet {i | 2^n ≤ (run i).dim} := MeasurableSet.of_discrete
  refine ⟨Fin k,inferInstance,lottery w,lottery_prob p s,run,exact_lottery p s e,?_,ms,?_⟩
  · intro i j hi hj
    refine ⟨lottery_int _ _,?_⟩
    rw [lottery_mean p]
    exact r i j hi hj
  · rw [← integral_indicator_one ms,lottery_mean p]
    refine Eq.trans (sum_congr rfl ?_) c
    intro i _
    change w i * {j | 2^n ≤ (run j).dim}.indicator (1 : Fin k → ℝ) i =
      if 2^n ≤ (run i).dim then w i else 0
    simp [Set.indicator,mul_ite]

/-- The minimum is attained on one law, and every admissible law is bounded below. -/
theorem minimum {t : Sheet} (f : Feasible n t) : IsLeast (prices n t) (tariff n t) := by
  refine ⟨upper_bound f,?_⟩
  rintro _ ⟨Ω,_,μ,_,run,h,r,s,rfl⟩
  exact lower_bound h r s

end LastCut
