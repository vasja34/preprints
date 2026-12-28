module

public import HiddenSigns.Width

@[expose] public section
noncomputable section
namespace HiddenSigns


namespace Reader

def good := upperGap 8
def bad := leftGap 12

def peak (a b c d : ℝ) := max (max a b) (max c d)
def price := peak (1/4) (1/4) (1/4) (1/4)
def small := (2*price)/2^(2*3:ℕ)
def baseBias := 8/9 * rate 3
def gap := upperGap 3

def miss (a b c d : Bool) : ℕ :=
  (a ^^ b).toNat + (b ^^ c).toNat + (c ^^ d).toNat + (!(d ^^ a)).toNat

theorem square_miss : ∀ a b c d, 1 ≤ miss a b c d := by decide

theorem worst_link (a b c d : ℝ) (h : 1 ≤ a+b+c+d) : 1/4 ≤ peak a b c d := by
  have t : max a b ≤ peak a b c d := le_max_left _ _
  have u : max c d ≤ peak a b c d := le_max_right _ _
  linarith [le_max_left a b, le_max_right a b, le_max_left c d, le_max_right c d]

theorem eight_rows : Reader.good < 1 / 20 := by norm_num [good,upperGap,rate]
theorem twelve_rows : 1 / 100 < Reader.bad := by norm_num [bad,leftGap,rate,offset]
theorem square_price : Reader.price = 1 / 4 := by simp [price,peak]
theorem threshold_error : Reader.small = 1 / 128 := by norm_num [small,square_price]
theorem cube_bias : Reader.baseBias = 3 / 8 := by norm_num [baseBias,rate]
theorem cube_gap : Reader.gap = 3 / 16 := by norm_num [gap,upperGap,rate]

theorem seven_impossible (m : ℕ) (h : 2 ≤ m) (k : m ≤ 7) :
    1/20 < leftGap m := exclude_earlier m 7 h k _ (by norm_num [rate])
theorem twelve_impossible (m : ℕ) (h : 2 ≤ m) (k : m ≤ 12) :
    1/100 < leftGap m := exclude_earlier m 12 h k _ (by norm_num [rate])
theorem fourteen_sufficient : upperGap 14 < 1/100 := by norm_num [upperGap,rate]

end Reader
end HiddenSigns
