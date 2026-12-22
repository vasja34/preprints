module

public import Borrowing.PolynomialList

@[expose] public section

/-! Count every amplitude meeting a threshold, including every tie. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {x y : ℝ}

def hits (u : Fin n → ℝ) (t : ℝ) := ∑ i, if t ≤ u i then (1:ℝ) else 0

theorem hits_card (u : Fin n → ℝ) (t : ℝ) :
    hits u t = ((univ.filter fun i => t ≤ u i).card : ℝ) := by
  simp [hits]

theorem hits_rank {u : Fin n → ℝ} (h : Antitone u) (i : Fin n) (t : ℝ) :
    t ≤ u i ↔ slot i ≤ hits u t := by
  rw [hits_card,slot,← Nat.cast_add_one,Nat.cast_le]
  constructor
  · intro ht
    rw [← Fin.card_Iic]
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,ht.trans (h (mem_Iic.mp hj))⟩
  · intro ht
    by_contra! he
    have hu : (univ.filter fun j => t ≤ u j) ⊆ Iio i := by
      intro j hj
      apply mem_Iio.mpr
      by_contra! hj'
      exact he.not_ge ((mem_filter.mp hj).2.trans (h hj'))
    have hc := card_le_card hu
    rw [Fin.card_Iio] at hc
    exact (Nat.not_succ_le_self _) (ht.trans hc)

theorem floor_count (hx : 0 ≤ x) (hx' : x ≤ n) :
    (∑ i : Fin n, if slot i ≤ x then (1:ℝ) else 0) = (⌊x⌋₊:ℝ) := by
  unfold slot
  rw [Fin.sum_univ_eq_sum_range (fun i => if (i:ℝ)+1 ≤ x then (1:ℝ) else 0)]
  have he : (range n).filter (fun i : ℕ => (i:ℝ)+1 ≤ x) = range ⌊x⌋₊ := by
    ext i
    have ht : ⌊x⌋₊ ≤ n := Nat.floor_le_of_le hx'
    simp only [mem_filter,mem_range,← Nat.cast_add_one,← Nat.le_floor_iff hx]
    omega
  rw [← sum_filter,he]
  simp

def branchCount (k n : ℕ) (p x : ℝ) := hits (fun i : Fin n => entry k i * √p) (level x)

theorem if_active (k : ℕ) [NeZero k] [NeZero n] {p : ℝ} (hp : 0 < p)
    (hx : 0 ≤ x- -log p) (hx' : x- -log p ≤ log n) :
    branchCount k n p x = (⌊census k (log n) (x- -log p)⌋₊:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hu : census k (log n) (x- -log p) ≤ n := by
    apply le_trans ((census_strict k (log n)).monotoneOn ⟨hx,hx'⟩
      ⟨log_natCast_nonneg n,le_rfl⟩ hx')
    rw [(census_ends _ _).2,exp_log hn]
  rw [branchCount,hits,← floor_count (census_positive k hx hx').le hu]
  simp only [entry,level_product _ hp,level_le,← le_sub_iff_add_le,locate_mass k _ hx hx']

theorem if_absent (k n : ℕ) {p : ℝ} (hp : 0 < p) (hx : x < -log p) :
    branchCount k n p x = 0 := by
  unfold branchCount hits
  apply sum_eq_zero
  intro i _
  simp only [entry,level_product _ hp,level_le]
  apply ite_eq_right
  linarith only [hx,(mass_log_range k i).1]

theorem if_zero (k n : ℕ) (x : ℝ) : branchCount k n 0 x = 0 := by
  simp [branchCount,hits,not_le.mpr (level_positive x)]

theorem count_nonneg (k n : ℕ) (p x : ℝ) : 0 ≤ branchCount k n p x := by
  rw [branchCount,hits_card]
  positivity

theorem count_le_size (k n : ℕ) (p x : ℝ) : branchCount k n p x ≤ n := by
  rw [branchCount,hits_card,Nat.cast_le]
  exact (card_filter_le _ _).trans_eq (by simp)

def productCount (k n : ℕ) (p : Spectrum m) (x : ℝ) := ∑ j, branchCount k n (p j) x

theorem count_rank (k : ℕ) [NeZero n] (p : Spectrum m) (i : Fin (n*m)) (x : ℝ) :
    level x ≤ heightsAt k p i ↔ slot i ≤ productCount k n p x := by
  rw [hits_rank (heights_ordered k p) i, hits,
    heights_sum k p (fun z => if level x ≤ z then (1:ℝ) else 0),sum_comm]
  rfl

end Borrowing
