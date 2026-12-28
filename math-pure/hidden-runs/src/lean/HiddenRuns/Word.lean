module

public import HiddenRuns.Chart

@[expose] public section
noncomputable section
namespace HiddenRuns


def priv (r : ℝ) := r^2-3*r+1
def center (r : ℝ) := (r-1)*(r+2)
def leaf (r : ℝ) := r^2-r+1
def inputBits (r : ℝ) := r+(r-1)*(r+1+priv r)
def bits (r : ℝ) := (r-1)*(r^2+3)
def overlap (r : ℝ) := 2*(r-1)*(2*r-1)+(r-1)*(r-2)^2
def edge (r : ℝ) := r/((r-1)*bits r)

theorem count_center (r : ℝ) : center r = (r-1)+(r-1)*(r+1) := by unfold center; ring
theorem count_leaf (r : ℝ) : leaf r = (r-1)+(r+1)+priv r := by unfold leaf priv; ring
theorem count_date (r : ℝ) : bits r = center r+(r-1)*leaf r := by unfold bits center leaf; ring

theorem positive_data (r : ℝ) (h : 3 ≤ r) :
    1 ≤ priv r ∧ 7 ≤ leaf r ∧ 10 ≤ center r ∧ 24 ≤ bits r := by
  unfold priv leaf center bits
  refine ⟨by nlinarith, by nlinarith, by nlinarith,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (show 12 ≤ r^2+3 by nlinarith) (by linarith : 0 ≤ r-1)]

theorem dominance (r : ℝ) : bits r - overlap r = r-1 := by unfold bits overlap; ring

theorem match_gap (r : ℝ) :
    (2*r-1)^2*(r-1)*leaf r-(r+2)*(leaf r+(r-2)^2)^2 =
    12*(r-3)^3+54*(r-3)^2+81*(r-3)+30 := by unfold leaf; ring

theorem match_strict (r : ℝ) (h : 3 ≤ r) :
    (r+2)*(leaf r+(r-2)^2)^2 < (2*r-1)^2*(r-1)*leaf r := by
  have u : 0 ≤ r-3 := by linarith
  linarith [match_gap r, pow_nonneg u 3,sq_nonneg (r-3)]

theorem weighted_strict (r : ℝ) (h : 3 ≤ r) :
    leaf r+(r-2)^2 < (r-1)*(2*r-1) := by unfold leaf; nlinarith

theorem private_fraction (r : ℝ) (h : 3 ≤ r) :
    bits r / 12 ≤ (r-1)*priv r := by
  have a : r^2+3 ≤ 12*priv r := by unfold priv; nlinarith
  unfold bits
  linarith [mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ r-1)]

theorem upper_row (r : ℝ) (h : 3 ≤ r) :
    bits r + overlap r + r ≤ 49/24 * bits r := by
  linarith [dominance r,(positive_data r h).2.2.2]

end HiddenRuns
