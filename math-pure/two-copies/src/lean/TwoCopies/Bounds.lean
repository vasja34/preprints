module

public import TwoCopies.Sectors

@[expose] public section
noncomputable section
namespace TwoCopies


variable {ι : Type*}

theorem layer_cap (s : Finset ι) (v : ι → ℝ) (b : ℝ)
    (lo : ∀ i ∈ s, 0 ≤ v i) (hi : ∀ i ∈ s, v i ≤ b) :
    ∑ i ∈ s, (v i)^2 ≤ b * ∑ i ∈ s, v i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i h => by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hi i h) (lo i h)

theorem six (s : Finset ι) (m d a : ℝ) (card : s.card = 6)
    (bound : ∑ _ ∈ s, (m-d) ≤ (1-a)^2) :
    m ≤ d+(1-a)^2/6 := by
  rw [Finset.sum_const,nsmul_eq_mul,card] at bound
  norm_num at bound
  linarith

theorem chord (a b m : ℝ) (lo : 0 ≤ a) (hi : a ≤ 1)
    (bound : m ≤ b*a/2+(1-a)^2/6) : m ≤ max (1/6) (b/2) := by
  let c := max (1/6) (b/2)
  have e : b/2 ≤ c := le_max_right _ _
  have f : 1/6 ≤ c := le_max_left _ _
  change m ≤ c
  nlinarith [mul_le_mul_of_nonneg_right e lo,
    mul_le_mul_of_nonneg_right f (show 0 ≤ 1-a by linarith)]

theorem cover (ρ b : ℝ) (hi : b ≤ 1)
    (e : 4*ρ ≤ max (1/6) (b/2)) : 7/8 ≤ 1-ρ := by
  rcases le_max_iff.mp e with h|h <;> linarith

theorem end_iff (ρ b : ℝ) (hi : b ≤ 1)
    (l : b^2/2 ≤ 4*ρ) (e : 4*ρ ≤ max (1/6) (b/2)) :
    1-ρ = 7/8 ↔ b = 1 := by
  have q := cover ρ b hi e
  constructor
  · intro z
    rcases le_max_iff.mp e with h|h <;> linarith
  · intro z
    rw [z] at l
    linarith

theorem inverse (ρ b : ℝ) (l : b^2/2 ≤ 4*ρ)
    (e : 4*ρ ≤ max (1/6) (b/2)) (high : 1-ρ < 23/24) :
    8*ρ ≤ b ∧ b ≤ Real.sqrt (8*ρ) := by
  constructor
  · rcases le_max_iff.mp e with h|h <;> linarith
  · nlinarith [Real.sq_sqrt (show 0 ≤ 8*ρ by linarith),
      Real.sqrt_nonneg (8*ρ)]

theorem missing (n : ℕ) (b : ℝ) (lo : 0 ≤ b) (hi : b ≤ 1) :
    1-b^n ≤ n*(1-b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ lo hi (n:=n))
      (show 0 ≤ 1-b by linarith)]

theorem bracket (x y p c : ℝ) (j : p ≤ 1)
    (lo : 0 ≤ y) (hi : y ≤ c) (l : p*y ≤ x) (u : x ≤ p*y+c*(1-p)) :
    |x-y| ≤ c*(1-p) := by
  apply abs_le.mpr
  constructor
  · nlinarith
  · nlinarith


theorem switch {K : Type*} [Field K] [CharZero K] (t : K) : (1-t)^2 - (1-t) + 1 = t^2-t+1 := by ring

theorem fixed {K : Type*} [Field K] [CharZero K] (t : K) (nz : t ≠ 0) (ne : t ≠ 1) :
    (t = 1-t → t = 1/2) ∧
    (t = 1/t → t = -1) ∧
    (t = t/(t-1) → t = 2) ∧
    (t = 1/(1-t) → t^2-t+1 = 0) ∧
    (t = (t-1)/t → t^2-t+1 = 0) := by
  refine ⟨fun h => by linear_combination (norm := ring) h / 2,?_,?_,?_,?_⟩
  · intro h
    have e : (t-1)*(t+1) = 0 := by
      linear_combination (eq_div_iff nz).mp h
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne))
  · intro h
    have e : t*(t-2) = 0 := by
      linear_combination (eq_div_iff (sub_ne_zero.mpr ne)).mp h
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz)
  · intro h
    linear_combination - (eq_div_iff (sub_ne_zero.mpr ne.symm)).mp h
  · intro h
    linear_combination (eq_div_iff nz).mp h

end TwoCopies
