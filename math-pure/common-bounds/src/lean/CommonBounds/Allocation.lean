module

public import CommonBounds.Widths

/-! # A second batch chosen from potentially inconsistent first readings -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {k i : ℕ} {q d : ℝ → ℝ} {ε : ℝ}

def safeWidth (k : ℕ) (d : ℝ → ℝ) (ε : ℝ) (i : ℕ) :=
  max 0 (outerWidth k d i-4*k*ε)

def insertions (k : ℕ) (d : ℝ → ℝ) (ε : ℝ) (i : ℕ) : ℕ := ⌊k*safeWidth k d ε i⌋₊

def pieces (k : ℕ) (d : ℝ → ℝ) (ε : ℝ) (i : ℕ) := insertions k d ε i+1

theorem Readings.slope_noise (g : Readings k q d ε) (i : ℕ) :
    |padded k d i-padded k (inputDiagonal q) i| ≤ 2*k*ε := by
  have e := g.1
  have v : 0 ≤ 2*k*ε := by positivity
  cases i with
  | zero => simpa [padded] using v
  | succ i =>
    by_cases h : i < k
    · have p : 0 < k := by omega
      obtain ⟨a,b⟩ := g.2 (mark_node p h.le)
      obtain ⟨c,f⟩ := g.2 (mark_node p h)
      have m := (Nat.cast_nonneg (α := ℝ) k)
      simp only [padded,h,ite_true,abs_le]
      constructor <;> linarith only [mul_le_mul_of_nonneg_left a m,mul_le_mul_of_nonneg_left b m,
        mul_le_mul_of_nonneg_left c m,mul_le_mul_of_nonneg_left f m]
    · simpa [padded,h] using v

theorem Readings.width_noise (g : Readings k q d ε) (h : Tent q) (u : i < k) :
    outerWidth k (inputDiagonal q) i-8*k*ε ≤ safeWidth k d ε i ∧
    safeWidth k d ε i ≤ outerWidth k (inputDiagonal q) i := by
  obtain ⟨a,b⟩ := abs_le.mp (g.slope_noise i)
  obtain ⟨c,f⟩ := abs_le.mp (g.slope_noise (i+2))
  unfold safeWidth
  constructor
  · exact le_trans (by unfold outerWidth; linarith) (le_max_right _ _)
  · apply max_le (h.width_nonneg u)
    unfold outerWidth
    linarith

theorem Readings.batch_budget (g : Readings k q d ε) (h : Tent q) :
    k+1+∑ i ∈ Finset.range k, insertions k d ε i ≤ 5*k+1 := by
  have v : ∑ i ∈ Finset.range k, insertions k d ε i ≤ 4*k := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.total_width k) (Nat.cast_nonneg k))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i u
    have l : 0 ≤ safeWidth k d ε i := le_max_left _ _
    exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) l)).trans
      (mul_le_mul_of_nonneg_left (g.width_noise h (Finset.mem_range.mp u)).2 (Nat.cast_nonneg k))
  omega

theorem Readings.piece_scale (g : Readings k q d ε) (h : Tent q) (u : i < k) :
    outerWidth k (inputDiagonal q) i / (4*k*pieces k d ε i) ≤ 1/(4*(k:ℝ)^2)+2*ε := by
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have np : (1:ℝ) ≤ pieces k d ε i := by unfold pieces; norm_num
  have f : k*safeWidth k d ε i ≤ (pieces k d ε i:ℝ) := by
    rw [pieces,Nat.cast_add_one,insertions]
    exact (Nat.lt_floor_add_one _).le
  have n0 : (0:ℝ) < pieces k d ε i := by linarith
  have a := mul_le_mul_of_nonneg_left (g.width_noise h u).1 kp.le
  have b := mul_le_mul_of_nonneg_left np (show 0 ≤ (k:ℝ)^2*ε from mul_nonneg (sq_nonneg _) g.1)
  field_simp
  linarith only [f,a,b]

end CommonBounds
