module

public import Borrowing.Edge
public import Borrowing.Jacobian
public import Borrowing.Moments

@[expose] public section

/-! The taper and the information caps are piecewise affine with controlled slopes. -/
noncomputable section
namespace Borrowing
open Real Filter Finset
open scoped Topology
variable {n m : ℕ} {t : ℝ}

def taper (n : ℕ) (t : ℝ) := max 0 (min 1 (edge n t - 1))
def clipped (n : ℕ) (h t : ℝ) := min h (edge n t / 64)
def cappedMean (n : ℕ) (p : Spectrum m) (t : ℝ) :=
  ∑ j, p j * clipped n (-log (p j)) t
def capDiff (n : ℕ) (p : Spectrum m) (j : Fin m) (t : ℝ) :=
  cappedMean n p t - clipped n (-log (p j)) t

theorem taper_range (n : ℕ) (t : ℝ) : 0 ≤ taper n t ∧ taper n t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem taper_off (h : edge n t ≤ 1) : taper n t = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

theorem taper_on (h : 2 ≤ edge n t) : taper n t = 1 := by
  rw [taper,min_eq_left (by linarith : 1 ≤ edge n t-1),max_eq_right zero_le_one]

theorem taper_continuous (n : ℕ) : Continuous (taper n) :=
  continuous_const.max (continuous_const.min ((edge_continuous n).sub continuous_const))

theorem clipped_continuous (n : ℕ) (h : ℝ) : Continuous (clipped n h) :=
  continuous_const.min ((edge_continuous n).div_const _)

theorem cap_diff_continuous (n : ℕ) (p : Spectrum m) (j : Fin m) : Continuous (capDiff n p j) :=
  (continuous_finsetSum _ fun _ _ => continuous_const.mul (clipped_continuous _ _)).sub
    (clipped_continuous _ _)

theorem edge_regular (n : ℕ) :
    ∀ᶠ t in cofinite, ∃ d, HasDerivAt (edge n) d t ∧ |d| ≤ 1 := by
  filter_upwards [eventually_cofinite_ne ((log n-2)/2)] with t ht
  have h : t+2 ≠ log n-t := fun e => ht (by linarith)
  rcases h.lt_or_gt with h|h
  · refine ⟨1,((hasDerivAt_id' t).add_const 2).congr_of_eventuallyEq ?_,by norm_num⟩
    filter_upwards [((continuous_id'.add continuous_const).continuousAt.eventually_lt
      (continuous_const.sub continuous_id').continuousAt h)] with x hx
    exact min_eq_left hx.le
  refine ⟨-1,((hasDerivAt_id' t).const_sub (log n)).congr_of_eventuallyEq ?_,by norm_num⟩
  filter_upwards [((continuous_const.sub continuous_id').continuousAt.eventually_lt
    (continuous_id'.add continuous_const).continuousAt h)] with x hx
  exact min_eq_right hx.le

theorem taper_regular (n : ℕ) :
    ∀ᶠ t in cofinite, ∃ d, HasDerivAt (taper n) d t ∧ |d| ≤ 1 := by
  filter_upwards [edge_regular n,edge_avoid n 1,edge_avoid n 2] with t hd h1 h2
  obtain ⟨d,hd,hd'⟩ := hd
  rcases h1.lt_or_gt with h|h
  · refine ⟨0,(hasDerivAt_const t 0).congr_of_eventuallyEq ?_,by norm_num⟩
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with x hx
    exact taper_off (le_of_lt hx)
  rcases h2.lt_or_gt with g|g
  · refine ⟨d,(hd.sub_const 1).congr_of_eventuallyEq ?_,hd'⟩
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h),
      hd.continuousAt.eventually (gt_mem_nhds g)] with x hx hx'
    rw [taper,min_eq_right (by linarith : edge n x - 1 ≤ 1),
      max_eq_right (by linarith : 0 ≤ edge n x - 1)]
  refine ⟨0,(hasDerivAt_const t 1).congr_of_eventuallyEq ?_,by norm_num⟩
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds g)] with x hx
  exact taper_on (le_of_lt hx)

theorem clipped_regular (n : ℕ) (h : ℝ) :
    ∀ᶠ t in cofinite, ∃ d, HasDerivAt (clipped n h) d t ∧ |d| ≤ 1/64 := by
  filter_upwards [edge_regular n,edge_avoid n (64*h)] with t hd h1
  obtain ⟨d,hd,hd'⟩ := hd
  rcases h1.lt_or_gt with g|g
  · refine ⟨d/64,(hd.div_const 64).congr_of_eventuallyEq ?_,by rw [abs_div]; norm_num; linarith⟩
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds g)] with x hx
    exact min_eq_right (by linarith : edge n x/64 ≤ h)
  refine ⟨0,(hasDerivAt_const t h).congr_of_eventuallyEq ?_,by norm_num⟩
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds g)] with x hx
  exact min_eq_left (by linarith : h ≤ edge n x/64)

end Borrowing
