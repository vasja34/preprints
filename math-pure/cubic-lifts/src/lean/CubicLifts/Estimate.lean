module

public import CubicLifts.Conditions

/-! Evaluation on the fixed field and the resulting point bound. -/

@[expose] public section
namespace CubicLifts.Stepanov
open Polynomial Finset

variable {K : Type} [Field K] {A B T E p n d D : ℕ}

theorem iter_add (P Q : K[X]) (l : ℕ) :
    derivative^[l] (P+Q) = derivative^[l] P + derivative^[l] Q := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem iter_constant {H : K[X]} (h : derivative H = 0) (Q : K[X]) (l : ℕ) :
    derivative^[l] (H * Q) = H * derivative^[l] Q := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [Function.iterate_succ_apply',ih,derivative_mul,h,zero_mul,zero_add]

theorem block_value [Fact p.Prime] [CharP K p] {r : K} (hr : r^p = r)
    (F : K[X]) (u v l : ℕ) (a : K) (w : Box A B → K) :
    (block F p u v a w l 0).eval r = (F.eval r)^v *
      (derivative^[l] (F^u * packet p a w)).eval r := by
  rw [packet, Finset.mul_sum, iterate_derivative_sum, block, eval_finsetSum, eval_finsetSum,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have h : derivative (C (w i)*(X-C a)^(p*i.1.val)) = 0 := by
    simp [derivative_mul,derivative_pow]
  rw [exponent, pow_add, show F^u * (C (w i) * ((X-C a)^(p*i.1.val) * (X-C a)^i.2.val)) =
    C (w i)*(X-C a)^(p*i.1.val) * (F^u * (X-C a)^i.2.val) by ring, iter_constant h]
  simp only [Function.iterate_zero_apply,eval_mul,eval_pow,eval_C,eval_sub,eval_X,
    pow_mul,sub_pow_char,hr]
  ring

theorem count_bound [CharP K p] {P : K[X]} (hP : P ≠ 0) (s : Finset K) (hD : D < p)
    (h : ∀ r ∈ s, ∀ l < D, (derivative^[l] P).eval r = 0) :
    s.card * D ≤ P.natDegree := by
  classical
  by_cases hd : D = 0
  · simp [hd]
  have e (r) (ha : r ∈ s) : D ≤ Multiset.count r P.roots := by
    rw [count_roots]
    have hh : D-1 < rootMultiplicity r P := by
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hP
      · exact fun m hm => h r ha m (by omega)
      · intro m hm hm0
        rw [mem_nonZeroDivisors_iff_ne_zero, Ne, CharP.cast_eq_zero_iff K p]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    omega
  calc
    _ = ∑ _ ∈ s, D := by simp
    _ ≤ ∑ r ∈ s, Multiset.count r P.roots := sum_le_sum e
    _ ≤ ∑ r ∈ P.roots.toFinset, Multiset.count r P.roots := by
      refine sum_le_sum_of_subset (fun r h' => ?_)
      rw [Multiset.mem_toFinset, ← Multiset.count_pos]
      exact lt_of_lt_of_le (by omega) (e r h')
    _ ≤ P.natDegree := by rw [Multiset.toFinset_sum_count_eq]; exact card_roots' P

theorem estimate [Fact p.Prime] [CharP K p] (hp : p = 2*n+1)
    {F : K[X]} {a : K} (hs : rootMultiplicity a F = 1) (hd : F.natDegree = d)
    (hab : D+2 ≤ A+B) (he : T+E ≤ A+B) (hA : A ≤ n) (hT : T ≤ n+1) (hD : D ≤ n)
    (dim : (∑ i : Fin D, width A B d i.val) < B*A+E*T)
    {z : K} (hz : z ≠ 0) (s : Finset K) (hr : ∀ r ∈ s, r^p = r)
    (hv : ∀ r ∈ s, F.eval r ^ n = z) :
    s.card * D ≤ max (p*(B-1)+(A-1)) (n*d+(p*(E-1)+(T-1))) := by
  obtain ⟨w, hw, h⟩ := auxiliary hd hab he hD p a z dim
  have hf : F ≠ 0 := by rintro rfl; simp at hs
  apply le_trans (count_bound (separated hp hA hT hf hs hw) s (show D < p by omega) ?_)
  · refine (natDegree_add_le _ _).trans (max_le_max (packet_degree _ _ _)
      (natDegree_mul_le.trans (Nat.add_le_add ?_ (packet_degree _ _ _))))
    rw [natDegree_pow,hd]
  · intro r hr' l hl
    have eq := congrArg (eval r) (h l hl)
    rw [mixed,eval_add,eval_mul,eval_C,block_value (hr r hr'),block_value (hr r hr'),
      hv r hr',pow_zero,pow_zero,one_mul,one_mul,← mul_add,eval_zero] at eq
    rw [iter_add,eval_add]
    exact (mul_eq_zero.mp eq).resolve_left hz

end CubicLifts.Stepanov
