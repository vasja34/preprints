import SymplecticTomography.ZeroMass
import SymplecticTomography.Laws

/-! All-threshold Gaussian observations include each calibrated reading.
Nothing is assumed about an ambient geometric space in this result. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory

namespace SymplecticTomography.Quadrant

theorem half_line : normal.real (Ici 0) = 1/2 := by
  rw [← measureReal_congr Ioi_ae_eq_Ici,← compl_Iic,measureReal_compl measurableSet_Iic,
    ← cdf_eq_real, show cdf normal 0 = 1/2 from Phi_zero]
  norm_num [measureReal_def]

theorem first_only (l a : ℝ) :
    prob l 0 0 a 0 = normal.real {t : ℝ | a ≤ l*t} := by
  have he : event l 0 0 a 0 = {t : ℝ | a ≤ l*t} ×ˢ univ := by ext; simp [event]
  rw [prob,he,measureReal_prod_prod]
  simp [measureReal_def]

theorem mul_le_zero {x : ℝ} (hx : 0 < x) (t : ℝ) : x*t ≤ 0 ↔ t ≤ 0 := by
  simpa using (mul_le_mul_iff_right₀ hx (b := t) (c := (0 : ℝ)))

theorem quadrant_angle {l s r m : ℝ} (hl : 0 < l) (hr : 0 < r) (hs : 0 ≤ s)
    (he : m^2 + s^2 = r^2) : prob l m s 0 0 = sector (m/r) := by
  rcases hs.eq_or_lt with h|h
  · subst s
    norm_num at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · subst m
      have hz : event l r 0 0 0 = Ici 0 ×ˢ univ := by
        ext t
        simp [event,mul_nonneg_iff_of_pos_left hl,mul_nonneg_iff_of_pos_left hr]
      rw [prob,hz,measureReal_prod_prod,half_line,div_self hr.ne',sector,arccos_one]
      simp only [measureReal_def,measure_univ,ENNReal.toReal_one]
      have hp := pi_pos
      field_simp
      ring
    · subst m
      have hz : event l (-r) 0 0 0 = ({0} : Set ℝ) ×ˢ univ := by
        ext t
        simp [event,mul_nonneg_iff_of_pos_left hl,mul_le_zero hr]
        exact le_antisymm_iff.trans (by tauto) |>.symm
      rw [prob,hz,measureReal_prod_prod,neg_div,div_self hr.ne',sector,arccos_neg_one]
      simp [measureReal_def]
  · have hy : m/r = sin (arctan (m/s)) := by
      rw [sin_arctan,div_pow,show 1 + m^2/s^2 = r^2/s^2 by rw [← he]; field_simp; ring,
        sqrt_div (sq_nonneg _), sqrt_sq h.le, sqrt_sq hr.le]
      field_simp
    have h₁ := arctan_lt_pi_div_two (m/s)
    have h₂ := neg_pi_div_two_lt_arctan (m/s)
    rw [probability hl h,neg_zero,zero_div,zero_div,zero_slope,hy,← cos_pi_div_two_sub,sector,
      arccos_cos (by linarith) (by linarith)]
    ring

variable {α : Type} [Fintype α] {G : Sq α}

theorem zero_pair (hg : G.PosDef) (x y : Vec α) :
    joint x y 0 0 G = overlap x y G := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      simp [joint,along,across,pair,energy,lengthOf,overlap,prob,event,measureReal_def]
    · have hs := length_pos hg hy
      have hz : event 0 0 (lengthOf G y) 0 0 = univ ×ˢ Iic 0 := by
        ext t
        simp [event,mul_le_zero hs]
      have hp : prob 0 0 (lengthOf G y) 0 0 = 1/2 := by
        rw [prob,hz,measureReal_prod_prod,← cdf_eq_real,show cdf normal 0 = 1/2 from Phi_zero]
        simp [measureReal_def]
      simpa [joint,along,across,pair,energy,lengthOf,overlap,hy] using hp
  have hl := length_pos hg hx
  by_cases hy : y = 0
  · subst y
    have hp : prob (lengthOf G x) 0 0 0 0 = 1/2 := by
      rw [first_only,show {t : ℝ | 0 ≤ lengthOf G x*t} = Ici 0 by
        ext; simp [mul_nonneg_iff_of_pos_left hl],half_line]
    simpa [joint,along,across,pair,energy,lengthOf,overlap,hx] using hp
  rw [joint,overlap,ite_eq_right hx,ite_eq_right hy,corr,← div_div]
  exact quadrant_angle hl (length_pos hg hy) (sqrt_nonneg _)
    ((rows hg x y).2.2.trans (length_sq hg y).symm)


def encode : Probe α → Request α
  | .cut x => ⟨x,0,1,0⟩
  | .meet x y => ⟨x,y,0,0⟩

theorem matches_rank (hg : G.PosDef) (q : Probe α) : query (encode q) G = readRank q G := by
  cases q with
  | meet x y => exact zero_pair hg x y
  | cut x =>
    have he : joint x 0 1 0 G = normal.real {t : ℝ | 1 ≤ √(energy x G) * t} := by
      simpa [joint,across,along,lengthOf,energy,pair] using first_only (lengthOf G x) 1
    change joint x 0 1 0 G = tailRank (energy x G)
    rw [he]
    by_cases hx : x = 0
    · norm_num [hx,energy,pair,tailRank,measureReal_def]
    exact normal_cut (pair_pos hg hx)

variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem fixed :
    Fixed query id (model ι) ((Mixed.design ι).map encode) := by
  intro G hg H hh h
  apply Mixed.fixed G hg H hh
  intro q hq
  rw [← matches_rank hg.1,← matches_rank hh.1]
  exact h _ (List.mem_map.mpr ⟨q,hq,rfl⟩)

theorem optimal [Nonempty ι] (n : ℕ) :
    Solves (query (α := Phase ι)) id n (model ι) ↔ budget ι ≤ n := by
  refine ⟨lower, fun hn => ((mixed_optimal n).mpr hn).simulate ?_⟩
  intro q
  refine ⟨encode q,fun G hg H hh he => ?_⟩
  rwa [matches_rank hg.1,matches_rank hh.1] at he

end SymplecticTomography.Quadrant
