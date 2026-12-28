module

public import CycleBirths.Images

@[expose] public section
noncomputable section
namespace CycleBirths

/-- Agreement on two equal marginals of mass one half. -/
def agree (M h image : ℝ) : ℝ := 1/2 - image/(M*h)

def fluctuation (M h image : ℝ) : ℝ := 4 * agree M h image

theorem padding_feasible (M u v s : ℝ) (h : 2*(u+v) ≤ M) (hs : 0 ≤ s) (hu : s ≤ u) :
    0 ≤ u-s ∧ u-s ≤ M/2-v := by constructor <;> linarith

theorem sign_law {M h : ℝ} (hm : 0 < M) (hh : 0 < h) (u s image : ℝ) :
    2 * ((M/2-u+s-image/h + (u-s))/(2*M)) = agree M h image := by
  unfold agree
  field_simp
  ring

theorem probability_range {M h y : ℝ} (hm : 0 < M) (hh : 0 < h)
    (hy : 0 ≤ y) (fits : 4*y ≤ M*h) : 1/4 ≤ agree M h y ∧ agree M h y ≤ 1/2 := by
  have hp : y/(M*h) ≤ 1/4 := (div_le_iff₀ (mul_pos hm hh)).mpr (by linarith)
  have hn : 0 ≤ y/(M*h) := div_nonneg hy (mul_pos hm hh).le
  unfold agree
  constructor <;> linarith

theorem restore_loss {M h : ℝ} (hm : 0 < M) (hh : 0 < h) (y r : ℝ) :
    M*h/4 * (fluctuation M h y - fluctuation M 1 r) = h*r - y := by
  unfold fluctuation agree
  field_simp
  ring

theorem recover_across {M h : ℝ} (hm : 0 < M) (hh : 0 < h) (n a b e r s t : ℝ) :
    rankFormula (h*n) a b e - h * rankFormula n r s t = M*h/4 *
      ((fluctuation M h a - fluctuation M 1 r) +
       (fluctuation M h b - fluctuation M 1 s) -
       (fluctuation M h e - fluctuation M 1 t)) := by
  unfold rankFormula
  rw [mul_sub (M*h/4), mul_add (M*h/4), restore_loss hm hh, restore_loss hm hh, restore_loss hm hh]
  ring

theorem table_tolerance {a d e a' d' e' t : ℝ} (c : ℝ)
    (ha : |a-a'| ≤ t/9) (hd : |d-d'| ≤ t/9) (he : |e-e'| ≤ t/9) :
    |rankFormula c a d e - rankFormula c a' d' e'| ≤ t/3 := by
  unfold rankFormula
  rw [abs_le] at ha hd he ⊢
  constructor <;> linarith

theorem diagram_tolerance {a b c d t : ℝ} (ha : |a| ≤ t)
    (hb : |b| ≤ t) (hc : |c| ≤ t) (hd : |d| ≤ t) :
    |a - b - c + d| ≤ 4*t := by
  rw [abs_le] at ha hb hc hd ⊢
  constructor <;> linarith

def tailBit (F θ : ℝ) := θ * (1 - F^2) + (1-θ) * (1-F)^2

theorem median_reply (θ : ℝ) : tailBit (1/2) θ = 1/4 + θ/2 := by
  unfold tailBit
  ring

theorem largest_split (F : ℝ) : (1 - F^2) - (1-F)^2 ≤ 1/2 := by
  nlinarith [sq_nonneg (F-1/2)]

end CycleBirths
