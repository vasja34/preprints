module

public import Borrowing.Information
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! An explicit operation raising the first unequal information moment by one. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m j k : ℕ} {r p : Spectrum m}

/-- Take the half-size copies of p, and two quarter-size copies of r. -/
def tripleRow (p r : Spectrum m) (i : Fin m × Fin 3) :=
  if i.2 = 0 then p i.1/2 else r i.1/4

def raiseSpectrum (p r : Spectrum m) : Spectrum (m*3) :=
  ⟨fun i => tripleRow p r (finProdFinEquiv.symm i), by
    intro i
    dsimp only [tripleRow]
    split
    · exact div_nonneg (p.nonneg _) (by norm_num)
    · exact div_nonneg (r.nonneg _) (by norm_num), by
    rw [← Equiv.sum_comp finProdFinEquiv _,Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    simp [tripleRow,Fin.sum_univ_succ]
    simp only [sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul,p.unit,r.unit]
    norm_num⟩

theorem raise_positive (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i) (i) :
    0 < raiseSpectrum p r i := by
  change 0 < tripleRow p r _
  unfold tripleRow
  split
  · exact div_pos (hp _) (by norm_num)
  · exact div_pos (hr _) (by norm_num)

def shiftedInfo (x : ℝ) (p : Spectrum m) (j : ℕ) :=
  ∑ i, p i * (x + -log (p i))^j

theorem shifted_entry (x c : ℝ) (hc : 0 < c) (j : ℕ) :
    x/c * (-log (x/c))^j = (x * (log c + -log x)^j)/c := by
  by_cases h : x = 0
  · simp [h]
  rw [log_div h hc.ne',neg_sub,sub_eq_add_neg]
  ring

theorem raise_moment (p r : Spectrum m) (j : ℕ) :
    moment (raiseSpectrum p r) j =
    (shiftedInfo (log 2) p j + shiftedInfo (2*log 2) r j)/2 := by
  have h4 : log (4:ℝ) = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
  unfold moment
  rw [← Equiv.sum_comp finProdFinEquiv _,Fintype.sum_prod_type]
  simp only [raiseSpectrum,Equiv.symm_apply_apply]
  simp [tripleRow,Fin.sum_univ_succ]
  simp only [shifted_entry _ 2 (by norm_num),shifted_entry _ 4 (by norm_num),h4]
  unfold shiftedInfo
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum]
  ring

theorem raise_agrees (h : agrees k r p) :
    agrees (k+1) (raiseSpectrum r p) (raiseSpectrum p r) := by
  intro j hj
  have hj' : agrees j r p := fun i hi => h i (by omega)
  rw [raise_moment,raise_moment,shiftedInfo,shiftedInfo,shiftedInfo,shiftedInfo]
  linarith only [cancel_shift (log 2) hj',cancel_shift (2*log 2) hj']

theorem next_shift (x : ℝ) (h : agrees k r p) :
    shiftedInfo x p (k+1) - shiftedInfo x r (k+1) =
      moment p (k+1) - moment r (k+1) +
        ((k:ℝ)+1)*x*(moment p k - moment r k) := by
  have he : ∑ a ∈ range k, moment p a * x^(k+1-a)*((k+1).choose a:ℝ) =
      ∑ a ∈ range k, moment r a * x^(k+1-a)*((k+1).choose a:ℝ) :=
    sum_congr rfl (fun a ha => by rw [h a (mem_range.mp ha)])
  rw [shiftedInfo,shiftedInfo,shifted_moment,shifted_moment,sum_range_succ _ (k+1),sum_range_succ _ (k+1),
    sum_range_succ _ k,sum_range_succ _ k,he]
  simp [Nat.choose_succ_self_right]
  ring

theorem raise_gap (h : agrees k r p) :
    moment (raiseSpectrum p r) (k+1) - moment (raiseSpectrum r p) (k+1) =
      (-log 2)*((k:ℝ)+1)*(moment p k - moment r k)/2 := by
  rw [raise_moment,raise_moment]
  linarith only [next_shift (log 2) h,next_shift (2*log 2) h]

end Borrowing
