module

public import Borrowing.Cluster

@[expose] public section

/-! The two extreme charges survive every matching. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n : ℕ} {d : ℝ}

theorem separated_minus {w : Catalyst n} (hd : 0 ≤ d) (h : d ≤ 1/2)
    {i k : Fin n} (hk : w i ≤ w k) (hi : ∀ j, w i ≤ w j ∨ w j+4*d*w k ≤ w i) (j : Fin n) :
    (w i*(lowerRatio d-1))^2 ≤ (w i*lowerRatio d-w j)^2 := by
  obtain ⟨_,ha,hb,_⟩ := lower_spec hd h
  have ht := mul_le_mul_of_nonneg_left ha (w.nonneg i)
  rcases hi j with hj|hj
  · simpa only [neg_sq] using pow_le_pow_left₀ (show 0 ≤ -(w i*(lowerRatio d-1)) by linarith)
      (show -(w i*(lowerRatio d-1)) ≤ -(w i*lowerRatio d-w j) by linarith) 2
  have he : -(w i*(lowerRatio d-1)) ≤ w i*lowerRatio d-w j := by
    linarith only [mul_le_mul_of_nonneg_left hb (w.nonneg i),hj,mul_le_mul_of_nonneg_left hk hd]
  simpa only [neg_sq] using pow_le_pow_left₀ (show 0 ≤ -(w i*(lowerRatio d-1)) by linarith) he 2

theorem binary_formula (hd : 0 ≤ d) (h : d ≤ 1/2) :
    binaryCharge d = ((upperRatio d-1)^2+(lowerRatio d-1)^2)/2 := by
  obtain ⟨ha,hb⟩ := binary_roots hd h
  change √(1/2+d) = _ at ha
  change √(1/2-d) = _ at hb
  rw [binaryCharge,ha,hb]
  linear_combination ((upperRatio d-1)^2+(lowerRatio d-1)^2) * sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)

theorem binary_entry (w : Catalyst n) (hd : 0 ≤ d) (h : d ≤ 1/2) (i : Fin n)
    (t : Fin 2) (j : Fin n × Fin 2) :
    (productEntry w (splitPair d hd h) (i,t)-productEntry w fair j)^2 =
    (w i*(if t = 0 then upperRatio d else lowerRatio d) - w j.1)^2/2 := by
  have he : √(splitPair d hd h t) = √(1/2)*(if t = 0 then upperRatio d else lowerRatio d) := by
    fin_cases t <;> simp [(binary_roots hd h).1,(binary_roots hd h).2]
  unfold productEntry
  dsimp only
  rw [fair_value,he]
  linear_combination (w i*(if t = 0 then upperRatio d else lowerRatio d) - w j.1)^2 *
    sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)

theorem endpoint_lower (w : Catalyst n) (hd : 0 ≤ d) (h : d ≤ 1/2) (k i : Fin n)
    (hk : ∀ j, w j ≤ w k) (hi : ∀ j, w i ≤ w j ∨ w j+4*d*w k ≤ w i) :
    w i^2 * binaryCharge d ≤ cost w fair (splitPair d hd h)^2 := by
  rw [binary_formula hd h,mul_div_assoc',mul_add,add_div,← mul_pow,← mul_pow]
  apply two_labels w _ _ k i
  · intro j
    rw [binary_entry,ite_eq_left rfl]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have ha := (upper_spec hd).1
    apply pow_le_pow_left₀ (mul_nonneg (w.nonneg i) (sub_nonneg.mpr ha))
    linarith only [mul_le_mul_of_nonneg_right (hk i) (sub_nonneg.mpr ha),hk j.1]
  intro j
  rw [binary_entry,ite_eq_right (by decide : (1:Fin 2) ≠ 0)]
  exact div_le_div_of_nonneg_right (separated_minus hd h (hk i) hi _) (by norm_num)

theorem binary_lower [NeZero n] (hd : 0 ≤ d) (h : d ≤ 1/2) (ht : 4*n*d ≤ 1) :
    (1-4*n*d)^2*binaryCharge d ≤ n*best n fair (splitPair d hd h)^2 := by
  obtain ⟨w,hw⟩ := best_attained (n:=n) fair (splitPair d hd h)
  obtain ⟨k,hp,hk⟩ := w.peak
  obtain ⟨i,hu,hi⟩ := separated w k (by positivity : 0 ≤ 4*d*w k)
  have he : (1-4*n*d)^2 ≤ n*w i^2 := by
    have ha := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ht) hp.le)
      (show (1-4*n*d)*w k ≤ w i by linarith) 2
    rw [mul_pow] at ha
    linarith only [mul_le_mul_of_nonneg_left (peak_mass hk) (sq_nonneg (1-4*n*d)),
      mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) n)]
  rw [← hw]
  linarith only [mul_le_mul_of_nonneg_right he ((sq_nonneg _).trans (charge_lower hd h)),
    mul_le_mul_of_nonneg_left (endpoint_lower w hd h k i hk hi) (Nat.cast_nonneg (α:=ℝ) n)]

end Borrowing
