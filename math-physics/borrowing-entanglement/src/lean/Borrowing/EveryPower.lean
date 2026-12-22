module

public import Borrowing.RaiseOrder
public import Borrowing.Hierarchy

@[expose] public section

/-! Rational full-support examples of each order. -/
noncomputable section
namespace Borrowing
open Real Filter Topology
variable {m k : ℕ} {p r : Spectrum m}

def reciprocalList (p : Spectrum m) := ∀ i, ∃ d : ℕ, 0 < d ∧ p i = 1/d

theorem reciprocal_positive (h : reciprocalList p) (i) : 0 < p i := by
  obtain ⟨d,hd,he⟩ := h i
  rw [he]
  positivity

theorem raise_reciprocal (hp : reciprocalList p) (hr : reciprocalList r) :
    reciprocalList (raiseSpectrum p r) := by
  intro i
  let l : Fin m × Fin 3 := finProdFinEquiv.symm i
  change ∃ d : ℕ, 0 < d ∧ tripleRow p r l = 1/d
  by_cases h : l.2 = 0
  · obtain ⟨d,hd,he⟩ := hp l.1
    refine ⟨d*2,by omega,?_⟩
    rw [tripleRow,ite_eq_left h,he]
    push_cast
    ring
  obtain ⟨d,hd,he⟩ := hr l.1
  refine ⟨d*4,by omega,?_⟩
  rw [tripleRow,ite_eq_right h,he]
  push_cast
  ring

def sixList : Spectrum 6 :=
  ⟨![1/3,1/3,1/12,1/12,1/12,1/12],by intro i; fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩

theorem six_reciprocal : reciprocalList sixList := by
  intro i
  fin_cases i
  · exact ⟨3,by decide,by norm_num [sixList]⟩
  · exact ⟨3,by decide,by norm_num [sixList]⟩
  all_goals exact ⟨12,by decide,by norm_num [sixList]⟩

theorem six_gap : moment sixList 1 - moment (uniform 6) 1 = (-log 2)/3 := by
  have h12 : log 12 = 2*log 2 + log 3 := by
    rw [show (12:ℝ) = 2^2*3 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
  have h6 : log 6 = log 2 + log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  rw [moment_one,moment_one,uniform_entropy]
  norm_num [entropy,sixList,Fin.sum_univ_succ,log_div,h12,h6]
  ring

def rationalGap (k : ℕ) := (-log 2)^k * (k.factorial:ℝ)/(3*2^(k-1))

theorem gap_succ (hk : 0 < k) :
    (-log 2)*((k:ℝ)+1)*rationalGap k/2 = rationalGap (k+1) := by
  unfold rationalGap
  rw [Nat.factorial_succ,pow_succ,Nat.add_sub_cancel,
    show (2:ℝ)^k = 2^(k-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hk]]
  push_cast
  ring

theorem every_moment (hk : 0 < k) :
    ∃ r p : Spectrum (2*3^k), reciprocalList r ∧ reciprocalList p ∧
    agrees k r p ∧ moment p k - moment r k = rationalGap k := by
  induction k, hk using Nat.le_induction with
  | base =>
    change ∃ r p : Spectrum 6, _
    exact ⟨uniform 6,sixList,fun _ => ⟨6,by decide,by simp [uniform]⟩,
      six_reciprocal,agrees_one _ _,by simpa [rationalGap] using six_gap⟩
  | succ k hk ih =>
    obtain ⟨r,p,hr,hp,h,hd⟩ := ih
    rw [pow_succ,← mul_assoc]
    refine ⟨raiseSpectrum r p,raiseSpectrum p r,raise_reciprocal hr hp,
      raise_reciprocal hp hr,raise_agrees h,?_⟩
    rw [raise_gap h,hd,gap_succ hk]

theorem rational_gap_ne (k : ℕ) : rationalGap k ≠ 0 := by
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  unfold rationalGap
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr h.ne'))
    (by positivity)) (by positivity)

end Borrowing
