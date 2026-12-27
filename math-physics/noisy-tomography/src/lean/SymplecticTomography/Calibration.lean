import SymplecticTomography.Angles

/-! Positive thresholds and the actual standard normal distribution. -/

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory

namespace SymplecticTomography

def normal : Measure ℝ := gaussianReal 0 1
instance normalProbability : IsProbabilityMeasure normal :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
instance normalNull : NullSingletonClass normal :=
  nullSingletonClass_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)

def Phi : ℝ → ℝ := cdf normal

theorem Phi_strict : StrictMono Phi := by
  intro a b hab
  have hn : normal (Ioc a b) ≠ 0 := by
    intro he
    have h := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) he
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h
    linarith
  have h := (cdf normal).measure_Ioc a b
  rw [measure_cdf] at h
  rw [h, Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos] at hn
  exact hn

theorem Phi_continuous : Continuous Phi := by
  rw [continuous_iff_continuousAt]
  intro a
  have h := (cdf normal).measure_singleton a
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  rw [Phi, (cdf normal).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf normal).rightLim_eq]
  exact le_antisymm ((cdf normal).mono.leftLim_le le_rfl) h

theorem Phi_zero : Phi 0 = 1/2 := by
  have hsym : normal.map (fun x => -x) = normal := by
    unfold normal
    rw [gaussianReal_map_neg, neg_zero]
  have hpre : (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 := by ext; simp
  have he : normal (Iic 0) = normal (Ioi 0) := by
    calc
      _ = normal.map (fun x => -x) (Iic 0) := by rw [hsym]
      _ = normal (Ici 0) := by rw [Measure.map_apply (by fun_prop) measurableSet_Iic, hpre]
      _ = _ := (measure_congr Ioi_ae_eq_Ici).symm
  have hm := measureReal_compl (μ := normal) (measurableSet_Iic (a := (0 : ℝ)))
  rw [compl_Iic, measureReal_def, ← he, ← measureReal_def] at hm
  have ht : normal.real univ = 1 := by simp [measureReal_def]
  rw [ht] at hm
  rw [Phi, cdf_eq_real]
  linarith

/-- The zero vector has no positive-threshold mass. -/
def tailRank (e : ℝ) := if 0 < e then 1 - Phi (Real.sqrt e)⁻¹ else 0

def decodeTail (l : ℝ) :=
  if l = 0 then 0 else (Function.invFun Phi (1 - l))⁻¹ ^ 2

theorem tail_open {e : ℝ} (he : 0 < e) : tailRank e ∈ Ioo (0 : ℝ) (1/2) := by
  have hp := Phi_strict (inv_pos.mpr (Real.sqrt_pos.mpr he))
  have hlt (x : ℝ) : Phi x < 1 :=
    (Phi_strict (lt_add_one x)).trans_le (cdf_le_one _ _)
  rw [Phi_zero] at hp
  rw [tailRank, ite_eq_left he]
  exact ⟨sub_pos.mpr (hlt _), by linarith⟩

theorem tail_left {e : ℝ} (he : 0 ≤ e) : decodeTail (tailRank e) = e := by
  rcases he.eq_or_lt with hz | hp
  · subst e
    simp [tailRank, decodeTail]
  have hn := (tail_open hp).1.ne'
  rw [decodeTail, ite_eq_right hn, tailRank, ite_eq_left hp, sub_sub_cancel,
    Function.leftInverse_invFun Phi_strict.injective _, inv_inv, Real.sq_sqrt he]

theorem tail_right {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) (1/2)) :
    0 < decodeTail l ∧ tailRank (decodeTail l) = l := by
  have hp : Phi 0 < 1-l := by rw [Phi_zero]; linarith [hl.2]
  have htop : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop normal
  obtain ⟨b, hb, hbp⟩ := ((htop.eventually_const_lt (sub_lt_self 1 hl.1)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc hbp Phi_continuous.continuousOn
    (show (1-l) ∈ Icc (Phi 0) (Phi b) from ⟨hp.le, hb.le⟩)
  have hap := Phi_strict.lt_iff_lt.mp (hp.trans_eq ha.symm)
  have hpos : 0 < a⁻¹ ^ 2 := by positivity
  rw [decodeTail, ite_eq_right hl.1.ne', ← ha, Function.leftInverse_invFun Phi_strict.injective _]
  refine ⟨hpos, ?_⟩
  rw [tailRank, ite_eq_left hpos, Real.sqrt_sq (inv_pos.mpr hap).le, inv_inv, ha, sub_sub_cancel]

theorem tail_inj {e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) :
    tailRank e = tailRank f ↔ e = f := by
  refine ⟨fun h => ?_, congrArg tailRank⟩
  exact (tail_left he).symm.trans ((congrArg decodeTail h).trans (tail_left hf))

end SymplecticTomography

