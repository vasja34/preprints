module

public import GaussianGroups.Rank

@[expose] public section
noncomputable section
namespace GaussianGroups

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

/-- Conditions on the average for two readings on opposite sides of shifted cuts. -/
theorem crossing {x y u s : ℝ} (hx : u ≤ x) (hy : y < u-s) :
    let a := (x+y)/2
    let d := x-y
    u-d/2 ≤ a ∧ a < u-s+d/2 ∧ (u-s+d/2)-(u-d/2) = max (d-s) 0 := by
  dsimp only
  rw [max_eq_left (by linarith)]
  exact ⟨by linarith,by linarith,by ring⟩

def density (x : ℝ) := Real.exp (-(x^2)/2) / Real.sqrt (2 * Real.pi)

theorem density_decreasing {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    density y ≤ density x := by
  unfold density
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

theorem shift_density {m : ℝ} (hm : 1 ≤ m) :
    m * density (Real.sqrt (2*Real.log m)) = 1 / Real.sqrt (2*Real.pi) := by
  rw [density,Real.sq_sqrt (by have := Real.log_nonneg hm; positivity)]
  rw [show -(2*Real.log m)/2 = - Real.log m by ring,Real.exp_neg,Real.exp_log (by linarith)]
  rw [←mul_div_assoc,mul_inv_cancel₀ (by linarith)]

theorem pair_bound {d r z : ℝ} (hd : 0 ≤ d) (dr : d ≤ r) (hz : 0 ≤ z) :
    d * density (r*z/d) ≤ r * density z := by
  have hn : 0 ≤ density z := by unfold density; positivity
  rcases hd.eq_or_lt with h|h
  · subst d; rw [zero_mul]; exact mul_nonneg dr hn
  have hj : z ≤ r*z/d := (le_div_iff₀ h).mpr (by nlinarith)
  exact (mul_le_mul_of_nonneg_left (density_decreasing hz hj) hd).trans
    (mul_le_mul_of_nonneg_right dr hn)

variable {L ι : Type*} [CompleteRankLattice L] [Fintype ι]

/-- Quantitative shift conclusion conditional only on the per-pair crossing
    charges and two one-sided changes for the Gaussian family. -/
theorem comparison_bound (X Y tight loose : ι → L) (d : ι → ℝ) {r m z : ℝ}
    (size : (Fintype.card ι : ℝ) = m) (hm : 1 ≤ m) (_hr : 0 ≤ r)
    (scale : z = Real.sqrt (2*Real.log m))
    (small : ∀ i, d i ∈ Set.Icc 0 r)
    (l : ∀ i, missed (tight i) (X i) ≤ d i * density (r*z/d i))
    (u : ∀ i, missed (X i) (loose i) ≤ d i * density (r*z/d i))
    (nazL : val (⨅ i, Y i) ≤ val (⨅ i,tight i) + r*z*(z+2))
    (nazU : val (⨅ i, loose i) ≤ val (⨅ i, Y i) + r*z*(z+2)) :
    |val (⨅ i,X i) - val (⨅ i,Y i)| ≤ r*(z*(z+2)+1/Real.sqrt (2*Real.pi)) := by
  have z0 : 0 ≤ z := scale.symm ▸ Real.sqrt_nonneg _
  have k : ∀ i, d i * density (r*z/d i) ≤ r*density z :=
    fun i => pair_bound (small i).1 (small i).2 z0
  have h := shifted_comparison Finset.univ X tight Y loose (fun _ => r*density z)
    (fun i _ => (u i).trans (k i)) (fun i _ => (l i).trans (k i))
    (bar := r*z*(z+2)) (by simpa using nazU) (by simpa using nazL)
  have e := shift_density hm
  rw [←scale] at e
  simp only [Finset.mem_univ,iInf_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,size] at h
  rw [← e]
  linarith

theorem power_lower {p q : ℝ} (hp : 0 ≤ p) (pq : p ≤ q) (n : ℕ) :
    ((n:ℝ)+1)*p^n*(q-p) ≤ q^(n+1)-p^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih hp
    have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp pq (n+1)) (sub_nonneg.mpr pq)
    rw [Nat.cast_succ, pow_succ q (n+1), pow_succ p (n+1)]
    rw [pow_succ p n] at *
    linarith

/-- The residual errors scale with a. There is no positive lower bound on it. -/
theorem small_radius_gap {a b c K p q X Y : ℝ} (n : ℕ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (pq : p ≤ q)
    (sep : c*a*b^2 ≤ ((n:ℝ)+1)*(q-p))
    (power : c ≤ p^n) (lossX : q^(n+1) - K*a*(1+b) ≤ X)
    (lossY : Y ≤ p^(n+1) + K*a)
    (room : 2*K*(2+b) ≤ c^2*b^2) :
    c^2*a*b^2/2 ≤ X-Y := by
  have h := power_lower hp pq n
  have s := mul_le_mul sep power hc (by positivity)
  linarith [mul_le_mul_of_nonneg_left room ha]

theorem positive_scale {mux t : ℝ} (hp : 0 < mux) (small : mux < 2*(1-t)) :
    1-mux+mux^2/2 < Real.exp (-mux*t) := by
  nlinarith [mul_lt_mul_of_pos_left small hp,Real.add_one_le_exp (-mux*t)]

end GaussianGroups
