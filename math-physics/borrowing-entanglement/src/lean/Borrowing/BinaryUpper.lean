module

public import Borrowing.BinaryLower

@[expose] public section

/-! The sharper geometric estimate retains the binary loss on both end labels. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n : ℕ} [NeZero n] {d : ℝ}

theorem first_column (hd : 0 ≤ d) (h : d ≤ 1/2) (i : Fin n) :
    neighborLoss n d hd h i 0 ≤ (if i = 0 then (upperRatio d-1)^2 else 0) + 16*d^4 := by
  unfold neighborLoss
  rw [geometric_charge hd h]
  obtain ⟨hb,hv,_,_⟩ := lower_spec hd h
  by_cases hi : i = 0
  · simp [hi,adjacent,neighbor]
    positivity
  have he : i.val ≠ 0 := by simpa using hi
  have ht : lowerRatio d ^ i.val = lowerRatio d ^ (i.val-1) * lowerRatio d := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  simp only [adjacent,neighbor,Equiv.coe_fn_mk,ite_true,ite_eq_right he,ite_eq_right hi,zero_add]
  rw [ht,mul_assoc,mul_comm (lowerRatio d),← mul_sub_one,mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (pow_nonneg hb _) (pow_le_one₀ hb hv))).trans (joint_spec hd h)

theorem second_column (hd : 0 ≤ d) (h : d ≤ 1/2) (i : Fin n) :
    neighborLoss n d hd h i 1 ≤ (if i = lastSlot n then (lowerRatio d-1)^2 else 0) := by
  unfold neighborLoss
  rw [geometric_charge hd h]
  obtain ⟨hb,hv,_,_⟩ := lower_spec hd h
  by_cases hi : i.val+1 < n
  · have he : i ≠ lastSlot n := by unfold lastSlot; intro he; have := congrArg Fin.val he; simp at this; omega
    simp [adjacent,neighbor,hi,he,pow_succ]
  have he : i = lastSlot n := Fin.ext (show i.val = n-1 by omega)
  simp only [adjacent,neighbor,Equiv.coe_fn_mk,ite_eq_right (by decide : (1:Fin 2) ≠ 0),dite_eq_right hi,
    ite_eq_left he]
  rw [← mul_sub_one,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (pow_nonneg hb _) (pow_le_one₀ hb hv))


theorem two_ends (n : ℕ) [NeZero n] (hd : 0 ≤ d) (h : d ≤ 1/2) :
    2*geometricMass n d * cost (geometric n d) fair (splitPair d hd h)^2 ≤ 2*binaryCharge d+16*n*d^4 := by
  rw [cost_symm]
  have hp := geometric_positive n d
  apply (mul_le_mul_of_nonneg_left (pairing_le _ _ _ (adjacent n)) (by positivity)).trans
  simp only [mul_sum]
  change ∑ i, ∑ j, neighborLoss n d hd h i j ≤ _
  simp only [Fin.sum_univ_two,sum_add_distrib]
  apply (add_le_add (sum_le_sum (s:=univ) fun i _ => first_column hd h i)
    (sum_le_sum (s:=univ) fun i _ => second_column hd h i)).trans
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [binary_formula hd h]
  exact le_of_eq (by ring)


omit [NeZero n] in
theorem mass_bound (hd : 0 ≤ d) (h : d ≤ 1/2) :
    (n:ℝ)*(1-2*n*d) ≤ geometricMass n d := by
  have hs : ∀ i : Fin n, 1-2*n*d ≤ (lowerRatio d ^ i.val)^2 := by
    intro i
    have hu : (i.val:ℝ) ≤ n := Nat.cast_le.mpr i.isLt.le
    rw [← pow_mul,Nat.mul_comm,pow_mul,(lower_spec hd h).2.2.2,sub_eq_add_neg 1 (2*d)]
    linarith only [one_add_mul_le_pow (show -2 ≤ -(2*d) by linarith) i.val,
      mul_le_mul_of_nonneg_right hu hd]
  have he := sum_le_sum (s:=univ) fun i _ => hs i
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,geometricMass] using he

theorem binary_upper (hd : 0 ≤ d) (h : d ≤ 1/2) (ht : 4*n*d ≤ 1) :
    ((n:ℝ)*best n fair (splitPair d hd h)^2)*(1-2*n*d) ≤
    (1+8*n*d^2)*binaryCharge d := by
  have hp : 0 ≤ 1-2*n*d := by linarith
  have hs := pow_le_pow_left₀ (best_nonneg (n:=n) fair (splitPair d hd h))
    (best_le (geometric n d) _ _) 2
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp),
    mul_le_mul_of_nonneg_right (mass_bound (n:=n) hd h)
      (sq_nonneg (cost (geometric n d) fair (splitPair d hd h))),
    two_ends n hd h, mul_le_mul_of_nonneg_left (charge_lower hd h)
      (show 0 ≤ (n:ℝ)*d^2 by positivity)]

end Borrowing
