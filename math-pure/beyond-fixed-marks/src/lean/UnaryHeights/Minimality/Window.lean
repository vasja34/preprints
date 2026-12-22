module

public import UnaryHeights.Minimality.LocalRigidity

@[expose] public section

noncomputable section
namespace MinimalSystems
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem RankComparison MeasureTheory ProbabilityTheory Set Function
open IntegralRealization.Balance
variable (A : ArithmeticGaussianGeometry)
theorem half : num A (gauge 0) = (1:ℝ)/2 := by
  let _ : NullSingletonClass law := nullSingletonClass_gaussianReal one_ne_zero
  have mirror : law.map (fun x : ℝ => -x) = law := by rw [law,gaussianReal_map_neg,neg_zero]
  have e : law.real (Iic 0) = law.real (Ioi 0) := by
    conv_lhs => rw [← mirror,Measure.real,Measure.map_apply measurable_neg measurableSet_Iic]
    have h : (fun x : ℝ => -x) ⁻¹' (Iic (0:ℝ)) = Ici 0 := by ext; simp
    rw [h]
    exact measureReal_congr Ioi_ae_eq_Ici.symm
  have u := probReal_compl_eq_one_sub (μ := law) (s := Iic (0:ℝ)) measurableSet_Iic
  rw [compl_Iic,← e] at u
  rw [calibrate,zero_div,cdf_eq_real]
  linarith

theorem same_half (p : Nat.Primes) :
    let U := (A.F path).step 0
    rank (M := A.M) U = (1:ℝ)/2 ∧
    (A.pl p).T.localRank (A.realize p U) = (1:ℝ)/2 ∧
    rank (M := (A.res p).M) (A.red p U) = (1:ℝ)/2 := by
  let U := (A.F path).step 0
  exact ⟨half A,(A.isPure_and_localRank_eq_rank p U).2.trans (half A),(A.rank_red p U).trans (half A)⟩

theorem all_sizes (r : ℝ) (a : 0 < r) (b : r < 1) :
    ∃ t : ℝ, ∀ C : ArithmeticGaussianGeometry, num C (gauge t) = r := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atBot law).eventually
    (gt_mem_nhds (show 0 < 1-r by linarith))).exists
  obtain ⟨y,hy⟩ := ((tendsto_cdf_atTop law).eventually
    (lt_mem_nhds (show 1-r < 1 by linarith))).exists
  obtain ⟨z,hz⟩ := intermediate_value_univ x y continuous_cdf (show 1-r ∈ _ from ⟨hx.le,hy.le⟩)
  refine ⟨z*path.norm,fun C => ?_⟩
  rw [calibrate,mul_div_cancel_right₀ _ positive.ne',hz]
  ring

end MinimalSystems
