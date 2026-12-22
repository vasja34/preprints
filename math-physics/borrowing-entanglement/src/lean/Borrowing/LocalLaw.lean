module

public import Borrowing.BinaryUpper

@[expose] public section

/-! The order of choosing a catalyst and shrinking a perturbation changes the derivative. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {n : ℕ} {d : ℝ}

def nearby (d : ℝ) := if h : 0 ≤ d ∧ d ≤ 1/2 then splitPair d h.1 h.2 else fair

theorem nearby_value (hd : 0 ≤ d) (h : d ≤ 1/2) :
    nearby d = splitPair d hd h := by rw [nearby,dite_eq_left ⟨hd,h⟩]

theorem binary_squeeze [NeZero n] (hd : 0 < d) (h : d ≤ 1/2) (ht : 4*n*d ≤ 1) :
    (1-4*n*d)^2 ≤ n*best n fair (nearby d)^2/binaryCharge d ∧
    n*best n fair (nearby d)^2/binaryCharge d ≤ (1+8*n*d^2)/(1-2*n*d) := by
  have hb := (sq_pos_of_pos hd).trans_le (charge_lower hd.le h)
  rw [nearby_value hd.le h,le_div_iff₀ hb,div_le_div_iff₀ hb (by linarith : 0 < 1-2*n*d)]
  exact ⟨binary_lower hd.le h ht,binary_upper hd.le h ht⟩

theorem multiplicative_failure (w : Catalyst n) [NeZero n] :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/2 ∧ 4*n*d ≤ 1 ∧ 0 < best n fair (nearby d) ∧
      n*best n fair (nearby d)^2 ≤ 3*cost w fair (nearby d)^2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨d,hd,h,hu,he⟩ := charged w (1/(4*n)) (by positivity)
  have ht : 4*n*d ≤ 1 := (lt_div_iff₀' (by positivity : (0:ℝ)<4*n)).mp hu |>.le
  have hj := binary_upper hd.le h ht
  have ha : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hc : 1+8*n*d^2 ≤ 3/2 := by
    linarith only [pow_le_pow_left₀ (show 0 ≤ 4*(n:ℝ)*d by positivity) ht 2,
      mul_le_mul_of_nonneg_left ha (show 0 ≤ (n:ℝ)*d^2 by positivity)]
  refine ⟨d,hd,h,ht,?_,?_⟩
  · rw [nearby_value hd.le h]
    exact split_positive n hd h
  rw [nearby_value hd.le h,he]
  linarith only [hj,mul_le_mul_of_nonneg_right hc ((sq_nonneg _).trans (charge_lower hd.le h)),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ n*best n fair (splitPair d hd.le h)^2 by positivity)]

def reciprocalSum (x : ℝ) := 1 / (√(1/2+x)+√(1/2))^2

theorem charge_identity (hd : 0 < d) (h : d ≤ 1/2) :
    binaryCharge d/d^2 = reciprocalSum d + reciprocalSum (-d) := by
  have ha : 0 < √(1/2+d)+√(1/2) := by positivity
  have hb : 0 < √(1/2-d)+√(1/2) := by positivity
  have he : (√(1/2+d)-√(1/2))^2/d^2 = reciprocalSum d := by
    rw [reciprocalSum,div_eq_div_iff (by positivity) (by positivity),← mul_pow,
      mul_comm (_-_),← sq_sub_sq,sq_sqrt (by positivity),sq_sqrt (by norm_num)]
    ring
  have hf : (√(1/2-d)-√(1/2))^2/d^2 = reciprocalSum (-d) := by
    rw [reciprocalSum,← sub_eq_add_neg,div_eq_div_iff (by positivity) (by positivity),← mul_pow,
      mul_comm (_-_),← sq_sub_sq,sq_sqrt (by linarith),sq_sqrt (by norm_num)]
    ring
  rw [binaryCharge,add_div,he,hf]

theorem charge_limit : Tendsto (fun d => binaryCharge d/d^2) (𝓝[>] 0) (𝓝 1) := by
  have hr : Continuous reciprocalSum := by
    unfold reciprocalSum
    have hc : Continuous (fun x : ℝ => (√(1/2+x)+√(1/2))^2) := by fun_prop
    exact continuous_const.div hc (fun x => pow_ne_zero 2 (show 0 < √(1/2+x)+√(1/2) by positivity).ne')
  have he : reciprocalSum 0 + reciprocalSum (-0) = 1 := by
    rw [neg_zero,reciprocalSum,add_zero,← two_mul (√(1/2)),mul_pow,sq_sqrt (by norm_num)]
    norm_num
  have hh := ((hr.add (hr.comp continuous_neg)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  simp only [Function.comp_apply,Pi.add_apply,he] at hh
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with d hd
  exact (charge_identity hd.1 hd.2.le).symm

end Borrowing
