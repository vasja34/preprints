module

public import Borrowing.RateBound

@[expose] public section

/-! A common cutoff, a capped mean and a genuine allocation for each input spectrum. -/
noncomputable section
namespace Borrowing
open Real Filter MeasureTheory Finset
open scoped Topology
variable {m : ℕ} (n : ℕ) (p : Spectrum m)

theorem correction_continuous (j : Fin m) : Continuous (correction n p j) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_or_ge (edge n t) 1 with h | h
  · apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [(edge_continuous n).continuousAt.eventually (gt_mem_nhds h)] with x hx
    exact (correction_off p j (le_of_lt hx)).symm
  exact ((continuousAt_const.mul (taper_continuous n).continuousAt).mul
    (ratio_slope (zero_lt_one.trans_le h)).continuousAt).mul
      (cap_diff_continuous n p j).continuousAt

theorem correction_centered (t : ℝ) : ∑ j, p j * correction n p j t = 0 := by
  have h (i) : p i * correction n p i t =
      2*taper n t*ratio n t * (p i*capDiff n p i t) := by unfold correction; ring
  simp only [h,← mul_sum,cap_centered,mul_zero]

theorem correction_smooth (j : Fin m) :
    ∀ᶠ t in cofinite, ∃ d, HasDerivAt (correction n p j) d t ∧
      |d| ≤ 2/64*(1+π^2/4+2) := by
  filter_upwards [edge_avoid n 1,taper_regular n,cap_regular p n j] with t he hc hb
  rcases he.lt_or_gt with h|h
  · refine ⟨0,(hasDerivAt_const t 0).congr_of_eventuallyEq ?_,by rw [abs_zero]; positivity⟩
    filter_upwards [(edge_continuous n).continuousAt.eventually (gt_mem_nhds h)] with x hx
    exact correction_off p j (le_of_lt hx)
  obtain ⟨dc,hc,hc'⟩ := hc
  obtain ⟨db,hb,hb'⟩ := hb
  have hd := zero_lt_one.trans h
  have ht := taper_range n t
  refine ⟨_,((hc.const_mul 2).mul (ratio_slope hd)).mul hb,?_⟩
  exact correction_slope h.le ((abs_of_nonneg ht.1).trans_le ht.2)
    (ratio_size hd) (cap_size p j hd.le) hc' (ratio_curvature hd) hb'

theorem correction_regular : ∀ᶠ t in cofinite, regularPoint (correction n p) t := by
  apply eventually_all.mpr
  intro j
  filter_upwards [correction_smooth n p j] with t h
  obtain ⟨d,hd,hb⟩ := h
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  linarith only [correction_size n p j t,hb,pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2]

def cappedAdjustment : Adjustment p where
  u := correction n p
  continuous := correction_continuous n p
  small j t := (correction_size n p j t).trans (by norm_num)
  centered := correction_centered n p
  regular := correction_regular n p

def cappedAllocation := allocated (cappedAdjustment n p)

theorem positive_allocation :
    let A := cappedAllocation n p
    (∀ j s, p j/2 ≤ A.weights.rate j s ∧ A.weights.rate j s ≤ 3/2*p j) ∧
    (∀ s, 0 < s → ∑ j, A.pos j s = s) ∧ (∀ s, ∑ j, A.weights.rate j s = 1) ∧
    (∀ᵐ s ∂ray, ∀ j, HasDerivAt (A.pos j) (A.weights.rate j s) s) ∧
    (∀ j, 0 < p j → StrictMonoOn (A.pos j) (Set.Ioi 0) ∧
      Set.BijOn (A.pos j) (Set.Ioi 0) (Set.Ioi 0)) := by
  let U := cappedAdjustment n p
  exact ⟨allocation_rate U,fun _ h => allocation_unit U h,(allocated U).weights.unit,
    allocation_derivative U,fun j h => ⟨allocation_increasing U j h,allocation_bijection U j h⟩⟩

end Borrowing
