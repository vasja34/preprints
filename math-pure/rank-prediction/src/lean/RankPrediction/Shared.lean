module

public import RankPrediction.Reciprocal

@[expose] public section
noncomputable section
namespace RankPrediction

def share (r v s : ℝ) := min v (min (r/2) (r*s))

def peak (r v z : ℝ) := min (r*z) (v*(1-z))

theorem first_bounds {r v s : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    0 ≤ share r v s ∧ share r v s ≤ r/2 ∧ share r v s ≤ v ∧ share r v s ≤ r*s := by
  unfold share
  exact ⟨le_min hv (le_min (by linarith) (mul_nonneg hr hs)),
    (min_le_right ..).trans (min_le_left ..), min_le_left ..,
    (min_le_right ..).trans (min_le_right ..)⟩

theorem share_sum {ι : Type*} (l : Finset ι) (v : ι → ℝ) {V r : ℝ}
    (hv : ∑ i ∈ l, v i ≤ V) (pos : 0 < V) (hr : 0 ≤ r) :
    ∑ i ∈ l, share r (v i) (v i / V) ≤ min V r := by
  apply le_min
  · exact le_trans (Finset.sum_le_sum (fun i _ => min_le_left _ _)) hv
  calc
    _ ≤ ∑ i ∈ l, r * (v i/V) := Finset.sum_le_sum
      (fun _ _ => (min_le_right ..).trans (min_le_right ..))
    _ = r * ((∑ i ∈ l, v i)/V) := by rw [←Finset.mul_sum, Finset.sum_div]
    _ ≤ r := mul_le_of_le_one_right hr ((div_le_one pos).mpr hv)

theorem ratio_cap {r s v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (top : s ≤ 1) (split_v : v = s*(1-r)) :
    8*(1-s)*r*v ≤ r+v := by
  have a : 4*r*v ≤ s := by
    rw [split_v]
    nlinarith [mul_nonneg hs (sq_nonneg (2*r-1))]
  have b : 4*s*(1-s)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr top), sq_nonneg (2*s-1)]
  have c : 16*(1-s)^2*r*v ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg (1-s))]
  have d : (8*(1-s)*r*v)^2 ≤ (r+v)^2 := by
    linarith [mul_le_mul_of_nonneg_right c (mul_nonneg hr hv), sq_nonneg (r-v)]
  exact le_of_sq_le_sq d (by linarith)

theorem shared_cap {r v s : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (top : s ≤ 1) (split_v : v = s*(1-r)) (total : r+v ≤ 1) :
    8 * (r-share r v s)*v ≤ r+v := by
  have a : (r+v)^2 ≤ r+v := by nlinarith [mul_le_mul_of_nonneg_left total (add_nonneg hr hv)]
  have b := ratio_cap hr hv hs top split_v
  unfold share
  rcases le_total v (min (r/2) (r*s)) with u|u
  · rw [min_eq_left u]
    nlinarith [sq_nonneg (r-3*v)]
  rw [min_eq_right u]
  rcases le_total (r/2) (r*s) with w|w
  · rw [min_eq_left w]
    nlinarith [sq_nonneg (r-v)]
  rw [min_eq_right w]
  linarith

theorem half_envelope {r v z e : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (sum : r+v ≤ 1)
    (lo : 0 ≤ e) (hi : e ≤ peak r v z) :
    |e - peak (r/2) (v/2) z| ≤ z*(1-z)/2 := by
  have h : peak (r/2) (v/2) z = peak r v z / 2 := by
    unfold peak
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, min_div_div_right (by norm_num : (0:ℝ) ≤ 2)]
  have h' : peak r v z ≤ z*(1-z) := peak_error hz hz' sum
  rw [h, abs_le]
  constructor <;> linarith

theorem tight_lower {r v z A h : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hx : A ≤ r*z) (hy : A ≤ v*(1-z)) (hh : 0 ≤ h) (lim : h ≤ r)
    (cap : 8*(r-h)*v ≤ r+v) : A - h*z ≤ 1/8 := by
  rcases (add_nonneg hr hv).eq_or_lt with zero|pos
  · have n : r = 0 := by linarith
    have m : h = 0 := by linarith
    rw [n] at hx
    rw [m]
    linarith
  have t : (A - h*z)*(r+v) ≤ (r-h)*v := by
    linarith [mul_le_mul_of_nonneg_left hx (add_nonneg hv hh),
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr lim)]
  exact le_of_mul_le_mul_right (by linarith) pos

theorem first_gap {r v s z e : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (top : s ≤ 1) (split_v : v = s*(1-r)) (total : r+v ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (lo : 0 ≤ e) (hi : e ≤ peak r v z) :
    |e - peak (share r v s) (v/2) z| ≤ 1/8 := by
  have u := (first_bounds hr hv hs)
  have a := half_envelope hz hz' total lo hi
  rw [abs_le] at *
  have b : peak (share r v s) (v/2) z ≤ peak (r/2) (v/2) z :=
    min_le_min (mul_le_mul_of_nonneg_right u.2.1 hz) le_rfl
  have c : z*(1-z) ≤ 1/4 := by nlinarith [sq_nonneg (2*z-1)]
  have x := tight_lower hr hv (hi.trans (min_le_left ..))
    (hi.trans (min_le_right ..)) u.1 (by linarith [u.2.1]) (shared_cap hr hv hs top split_v total)
  have y : peak (r/2) (v/2) z ≤ v/2 * (1-z) := min_le_right ..
  constructor
  · linarith
  unfold peak
  rcases le_total (share r v s * z) (v/2*(1-z)) with h|h
  · rw [min_eq_left h]
    exact x
  rw [min_eq_right h]
  linarith

end RankPrediction
