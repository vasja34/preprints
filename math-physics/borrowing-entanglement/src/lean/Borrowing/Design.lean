module

public import Borrowing.Wave

@[expose] public section

/-! Generation and normalization of the universal list. -/
noncomputable section
namespace Borrowing
open Real Finset

variable {n m : ℕ}

theorem freq_pos (n : ℕ) : 0 < frequency n := by
  have := log_natCast_nonneg n
  unfold frequency
  positivity

theorem freq_end (n : ℕ) : frequency n * (log n + 2) = π := by
  unfold frequency
  have := log_natCast_nonneg n
  exact div_mul_cancel₀ _ (by positivity)

theorem argument_le {x : ℝ} (hx : 0 < x) (h : x ≤ n) : frequency n * (log x + 2) ≤ π :=
  (mul_le_mul_of_nonneg_left (add_le_add_left (log_le_log hx h) _) (freq_pos n).le).trans_eq
    (freq_end n)

theorem sample_nonneg {x : ℝ} (hx : 1 ≤ x) (h : x ≤ n) : 0 ≤ sample (frequency n) x :=
  div_nonneg (wave_nonneg (freq_pos n) (log_nonneg hx) (argument_le (by linarith) h)) (sqrt_nonneg _)

theorem raw_nonneg (i : Fin n) : 0 ≤ raw n i :=
  sample_nonneg (by simp) (by exact_mod_cast i.isLt)

theorem raw_antitone (n : ℕ) : Antitone (raw n) := by
  intro i j hij
  exact sample_antitone (freq_pos n) (by simp) (by exact_mod_cast Nat.succ_le_succ hij)
    (argument_le (by positivity) (by exact_mod_cast j.isLt))

theorem raw_final (i : Fin n) (hi : i.val+1 = n) : raw n i = 0 := by
  have e : (i.val:ℝ)+1 = n := by exact_mod_cast hi
  simp only [raw, e, sample, wave, freq_end, sin_pi, zero_div]

def energy (n : ℕ) := ∑ i, (raw n i)^2

theorem energy_pos (hn : 2 ≤ n) : 0 < energy n := by
  let i : Fin n := ⟨0,by omega⟩
  refine sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, pow_pos ?_ 2⟩
  simp only [raw, i, Nat.cast_zero, zero_add, sample, log_one, sqrt_one, div_one, wave]
  have hp := freq_pos n
  have h : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  exact div_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [freq_end n])) hp

def first (n : ℕ) [NeZero n] : Catalyst n :=
  ⟨fun i => if i = 0 then 1 else 0, by intro i; simp only; split <;> norm_num, by simp⟩

/-- The factor 1/frequency cancels in normalization. -/
def sine (n : ℕ) [NeZero n] : Catalyst n :=
  if hn : 2 ≤ n then
    ⟨fun i => raw n i / √(energy n),
      fun i => div_nonneg (raw_nonneg i) (sqrt_nonneg _), by
        simp only [div_pow, sq_sqrt (energy_pos hn).le]
        simp only [div_eq_mul_inv, ← sum_mul]
        rw [← div_eq_mul_inv]
        exact div_self (energy_pos hn).ne'⟩
  else first n

theorem sine_value [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    sine n i = raw n i / √(energy n) := by
  unfold sine
  erw [dite_eq_left hn]

theorem sine_single (i : Fin 1) : sine 1 i = 1 := by
  have e : i = 0 := Subsingleton.elim _ _
  unfold sine
  erw [dite_eq_right (by decide),e]
  rfl

theorem sine_antitone [NeZero n] (hn : 2 ≤ n) : Antitone (sine n) := by
  intro i j h
  rw [sine_value hn, sine_value hn]
  exact div_le_div_of_nonneg_right (raw_antitone _ h) (sqrt_nonneg _)

theorem sine_final [NeZero n] (hn : 2 ≤ n) (i : Fin n) (hi : i.val+1=n) :
    sine n i = 0 := by rw [sine_value hn, raw_final i hi, zero_div]

/-- Products of the samples with a finite target, before sorting and normalization. -/
def mixture (n : ℕ) (p : Spectrum m) (l : Fin (n*m)) : ℝ :=
  raw n (finProdFinEquiv.symm l).1 * √(p (finProdFinEquiv.symm l).2)

theorem mixture_pair (p : Spectrum m) (i : Fin n) (j : Fin m) :
    mixture n p (finProdFinEquiv (i,j)) = raw n i * √(p j) := by
  simp [mixture]

theorem mixture_nonneg (p : Spectrum m) (k : Fin (n*m)) : 0 ≤ mixture n p k :=
  mul_nonneg (raw_nonneg _) (sqrt_nonneg _)

/-- Sorting commutes with the positive normalization. -/
theorem sorted_mixture [NeZero n] (hn : 2 ≤ n) (p : Spectrum m) (k : Fin (n*m)) :
    sorted (mixture n p) k = √(energy n) * branch (sine n) p k := by
  have e : ∀ l, mixture n p l = √(energy n)*product (sine n) p l := by
    intro l
    rw [mixture, product, sine_value hn]
    have := sqrt_pos.mpr (energy_pos hn)
    field_simp
  have h : Antitone (mixture n p ∘ Tuple.sortDesc (product (sine n) p)) := by
    intro i j hij
    simp only [Function.comp_apply, e]
    exact mul_le_mul_of_nonneg_left (branch_ordered (sine n) p hij) (sqrt_nonneg _)
  exact (congrFun (Tuple.unique_antitone (Tuple.antitone_sortDesc _) h) k).trans (e _)

end Borrowing
