module
public import Calibration.Infimum
public import Calibration.Scale
@[expose] public section
noncomputable section
namespace Calibration
open Real

theorem first_case {a : ℝ} (ha : 1 < a) : value a 1 0 = 1 := by
  have h := anchor ha (by decide : 0 < 1) (le_refl (0:ℝ))
  have hl : ∀ b ∈ {b : ℝ | cert a 1 0 b}, 1 ≤ b := by
    intro b hb
    simpa using budget_lower ha le_rfl hb
  exact le_antisymm (by simpa using (show value a 1 0 ≤ 1+0 from csInf_le ⟨1,hl⟩ h))
    (le_csInf ⟨_,h⟩ hl)

def tent (l r t : ℝ) := t + max 0 (min (t-l) (r-t))/2

theorem tent_control {l r : ℝ} (hl : 0 ≤ l) (hr : l < r) :
    StrictMono (tent l r) ∧ (∀ t, ¬(l < t ∧ t < r) → tent l r t = t) ∧
    defect (tent l r) ((l+r)/2) = (r-l)/4 := by
  have hz : tent l r 0 = 0 := by
    unfold tent
    rw [max_eq_left ((min_le_left _ _).trans (by linarith))]
    ring
  refine ⟨?_,?_,?_⟩
  · intro x y h
    unfold tent
    simp only [max_def,min_def]
    split_ifs <;> linarith
  · intro t h
    unfold tent
    push Not at h
    by_cases hs : l < t
    · rw [max_eq_left ((min_le_right _ _).trans (by linarith [h hs]))]; ring
    · rw [max_eq_left ((min_le_left _ _).trans (by linarith))]; ring
  · rw [defect,hz]
    unfold tent
    rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    ring

theorem grid_order {a H x y q j k i : ℝ} (hq : 0 < q) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hj' : j < q) (hk' : k < q) (h : q*|a| ≤ H) (hu : H ≤ 1)
    (hx : q*x=i+j*a) (hy : q*y=i+1+k*a) :
    x < y ∧ y-x ≤ (1+H)/q := by
  have hs : |(k-j)*a| ≤ H ∧ |(k-j)*a| < 1 := by
    have hb : |k-j| < q := abs_lt.mpr ⟨by linarith,by linarith⟩
    rw [abs_mul]
    refine ⟨(mul_le_mul_of_nonneg_right hb.le (abs_nonneg _)).trans h,?_⟩
    rcases (abs_nonneg a).eq_or_lt with hz|hz
    · rw [← hz,mul_zero];norm_num
    exact (mul_lt_mul_of_pos_right hb hz).trans_le (h.trans hu)
  constructor
  · apply lt_of_mul_lt_mul_left _ hq.le;linarith [(abs_lt.mp hs.2).1]
  · rw [le_div_iff₀ hq];linarith [(abs_le.mp hs.1).2]

theorem pell_control {e b : ℝ} {N : ℕ} {i : ℕ}
    (hs : 1 ≤ (pell i).2 * √(2*e)) (hu : (pell i).2 * √(2*e) ≤ 3)
    (he : 0 ≤ e) (hb : cert (√2) N e b) : √(2*e)/(12*π) ≤ b := by
  let q := (pell i).2
  have hq : 0 < q := (pell_law i).1
  have hQ : (0:ℝ) < q := by positivity
  have hp := pi_pos
  have hd : (q:ℝ)*|q*√2-(pell i).1| ≤ 1/2 := (pell_approx i).2
  have hh : 1 ≤ (q:ℝ)^2*(2*e) := by
    rw [← sq_sqrt (by positivity : 0 ≤ 2*e),← mul_pow]
    exact one_le_pow₀ hs
  have hδ : 1/(2*(q:ℝ))*|q*√2-(pell i).1| ≤ e := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hQ
    linarith
  apply le_trans _ (ripple_loss hq (by positivity) (by field_simp;linarith) hδ hb)
  change (q:ℝ)*√(2*e) ≤ 3 at hu
  field_simp
  linarith

end Calibration
