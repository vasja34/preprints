module

public import FlagResolution.Design

/-! # Two-sided error bounds in terms of squared mass discrepancies -/

@[expose] public section
noncomputable section
namespace FlagResolution.Design
open Real Finset

variable {v : ℕ → ℝ} {n : ℕ}

def delta (v : ℕ → ℝ) (n i : ℕ) :=
  term v n i - 2*ideal n*amount v n i + ideal n^2

def fee (v : ℕ → ℝ) (n i : ℕ) :=
  588*ideal n^2*(pot (ideal n) (edge v n (i+1)) - pot (ideal n) (edge v n i))

def residue (n : ℕ) := 1176*I^2*log (size n + 1)/size n

theorem gap (g : Mesh v n) :
    size n * ∑ i ∈ range (n+1), delta v n i = size n * bill Q v n - I^2 := by
  unfold delta
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    prices,total g,Nat.cast_add,Nat.cast_one]
  change size n * (bill Q v n - 2 * ideal n * I + size n * ideal n ^ 2) = _
  have b := ideal_scale n
  rw [show size n * ideal n ^ 2 = I*ideal n by rw [sq,← mul_assoc,b]]
  linarith [congrArg (fun t : ℝ => t*I) b]

theorem fee_total (g : Mesh v n) :
    size n * ∑ i ∈ range (n+1), fee v n i = residue n := by
  unfold fee residue
  rw [← mul_sum,sum_range_sub (fun i => pot _ (edge v n i)),finish,start g,pot_span]
  unfold ideal
  have e := size_pos n
  field_simp
  ring

theorem bounds (g : Mesh v n) {i : ℕ} (hi : i ∈ range (n+1)) :
    (1/8)*(amount v n i-ideal n)^2 - fee v n i ≤ delta v n i ∧
    delta v n i ≤ 3*(amount v n i-ideal n)^2 + fee v n i := by
  obtain ⟨l,u⟩ := (cell g hi).adjust (ideal_pos n)
  have t : Calibration.fee (amount v n i) (edge v n (i+1)) (I-edge v n i) (ideal n)
      ≤ fee v n i := value (ideal_pos _) (cell g hi)
  exact ⟨(sub_le_sub_left t _).trans l,u.trans (add_le_add_right t _)⟩

theorem stability (g : Mesh v n) :
    (1/8)*dispersion v n - residue n ≤ size n * bill Q v n - I^2 ∧
    size n * bill Q v n - I^2 ≤ 3*dispersion v n + residue n := by
  have l := sum_le_sum (s := range (n+1)) (fun i hi => (bounds g hi).1)
  have r := sum_le_sum (s := range (n+1)) (fun i hi => (bounds g hi).2)
  rw [sum_sub_distrib,← mul_sum] at l
  rw [sum_add_distrib,← mul_sum] at r
  rw [← gap g,← fee_total g,dispersion]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left l (size_pos n).le,
    mul_le_mul_of_nonneg_left r (size_pos n).le]

theorem cauchy (g : Mesh v n) :
    I^2 ≤ 4*size n*bill Q v n ∧ 4*size n*bill Q v n ≤ 9*(I^2+dispersion v n) := by
  have l := sum_le_sum (s := range (n+1)) fun i hi => (cell g hi).low
  have u := sum_le_sum (s := range (n+1)) fun i hi => (cell g hi).high
  rw [← mul_sum,prices] at l
  rw [← mul_sum,← mul_sum,prices] at u
  have e : dispersion v n = size n*(∑ i ∈ range (n+1), amount v n i ^ 2)-I^2 := by
    simp_rw [dispersion,sub_sq,sum_add_distrib,sum_sub_distrib,
      show ∀ i, 2*amount v n i*ideal n = (2*ideal n)*amount v n i by intro; ring]
    rw [← mul_sum,total g,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    change size n * (_ - 2 * ideal n * I + size n * ideal n ^ 2) = _
    rw [show size n * ideal n ^ 2 = I*ideal n by rw [sq,← mul_assoc,ideal_scale]]
    linarith [congrArg (fun t : ℝ => t*I) (ideal_scale n)]
  constructor <;> linarith only [e,dispersion_nn v n,
    mul_le_mul_of_nonneg_left l (size_pos n).le,mul_le_mul_of_nonneg_left u (size_pos n).le]

end FlagResolution.Design
