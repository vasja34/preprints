module

public import Borrowing.Pairings

@[expose] public section

/-! Uniform replication in integer coordinates. Positions are zero based in this file. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n q : ℕ}

def extended (u : Fin n → ℝ) (i : ℕ) := if h : i < n then u ⟨i,h⟩ else 0

theorem extended_at (u : Fin n → ℝ) (i : Fin n) : extended u i = u i := by
  rw [extended,dite_eq_left i.isLt]

theorem extended_off (u : Fin n → ℝ) {i : ℕ} (hi : n ≤ i) : extended u i = 0 :=
  by rw [extended,dite_eq_right (not_lt.mpr hi)]

theorem extended_monotone {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : Antitone u) :
    Antitone (extended u) := by
  intro i j hij
  unfold extended
  split_ifs with hj hi hi
  · exact hs (show (⟨i,hi⟩:Fin n) ≤ ⟨j,hj⟩ from hij)
  · omega
  · exact hu _
  exact le_rfl

theorem extended_sum (u : Fin n → ℝ) (f : ℝ → ℝ) {m : ℕ} (h : n ≤ m) :
    ∑ i : Fin m, f (extended u i) = ∑ i, f (u i)+(m-n:ℕ)*f 0 := by
  have he : ∑ i, f (u i) = ∑ i ∈ range n, f (extended u i) := by
    simpa only [extended_at] using Fin.sum_univ_eq_sum_range (fun i => f (extended u i)) n
  rw [he,Fin.sum_univ_eq_sum_range (fun i => f (extended u i)),
    show range m = range (n+(m-n)) by rw [Nat.add_sub_of_le h],sum_range_add]
  have hz (i : ℕ) : extended u (n+i) = 0 := extended_off _ (Nat.le_add_right _ _)
  simp only [hz,sum_const,card_range,nsmul_eq_mul]

theorem branch_pure [NeZero q] (w : Catalyst n) (hs : Antitone w) :
    branch w (purePair q) = fun i : Fin (n*q) => extended w i.val := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  apply ordered_ext (branch_ordered w _) (fun _ _ hij => extended_monotone w.nonneg hs hij)
  intro f
  rw [sum_branch,extended_sum w f (Nat.le_mul_of_pos_right n hq)]
  have he (i : Fin n) :
      ∑ j, f (w i * √(purePair q j)) = f (w i) + ((q:ℝ)-1)*f 0 := by
    have ht (j : Fin q) :
        f (w i * √(purePair q j)) = (if j=0 then f (w i)-f 0 else 0) + f 0 := by
      by_cases hj : j = 0 <;> simp [purePair,hj]
    simp only [ht,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (Nat.le_mul_of_pos_right n hq),Nat.cast_mul]
  ring

theorem branch_uniform [NeZero q] (w : Catalyst n) (hs : Antitone w) :
    branch w (uniform q) = fun i : Fin (n*q) => w i.divNat / √q := by
  have h : product w (uniform q) = fun i : Fin (n*q) => w i.divNat/√q := by
    funext i
    simp only [product,finProdFinEquiv_symm_apply,uniform,sqrt_inv,
      div_eq_mul_inv,one_mul]
  have hu : Antitone (product w (uniform q)) := by
    rw [h]
    exact fun _ _ hij => div_le_div_of_nonneg_right
      (hs (Nat.div_le_div_right (Fin.le_def.mp hij))) (sqrt_nonneg _)
  rw [← h]
  apply ordered_ext (branch_ordered w _) hu
  exact sum_sorted _

theorem expanded_uniform [NeZero q] (w : Catalyst n) (hs : Antitone w) (i : ℕ) :
    extended (branch w (uniform q)) i = extended w (i/q) / √q := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold extended
  by_cases h : i < n*q
  · rw [dite_eq_left h,dite_eq_left ((Nat.div_lt_iff_lt_mul hq).mpr h),branch_uniform w hs]
    rfl
  rw [dite_eq_right h,dite_eq_right (mt (Nat.div_lt_iff_lt_mul hq).mp h),zero_div]

theorem expanded_pure [NeZero q] (w : Catalyst n) (hs : Antitone w) (i : ℕ) :
    extended (branch w (purePair q)) i = extended w i := by
  by_cases h : i < n*q
  · rw [extended,dite_eq_left h,branch_pure w hs]
  rw [extended_off _ (not_lt.mp h),extended_off _ ((Nat.le_mul_of_pos_right n
    (Nat.pos_of_ne_zero (NeZero.ne q))).trans (not_lt.mp h))]

end Borrowing
