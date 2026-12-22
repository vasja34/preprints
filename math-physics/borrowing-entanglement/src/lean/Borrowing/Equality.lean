module

public import Borrowing.Compact

@[expose] public section

/-! Exact equality under multiplication by the same nonzero list. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ}

theorem ordered_ext {a c : Fin n → ℝ} (ha : Antitone a) (hc : Antitone c)
    (he : ∀ f : ℝ → ℝ, ∑ i, f (a i) = ∑ i, f (c i)) : a = c := by
  suffices h : ∀ u v : Fin n → ℝ, Antitone u → Antitone v →
      (∀ f : ℝ → ℝ, ∑ i, f (u i) = ∑ i, f (v i)) → u ≤ v from
    le_antisymm (h a c ha hc he) (h c a hc ha fun f => (he f).symm)
  intro u v hu hv eq k
  by_contra! h
  let f := fun x => if u k ≤ x then (1:ℝ) else 0
  apply (eq f).symm.not_lt
  apply sum_lt_sum
  · intro i _
    rcases le_total i k with hi|hi
    · simp only [f,ite_eq_left (hu hi)]
      split <;> norm_num
    · simp only [f,ite_eq_right (not_le.mpr ((hv hi).trans_lt h))]
      split <;> norm_num
  · exact ⟨k,mem_univ _,by simp [f,not_le.mpr h]⟩

theorem Catalyst.peak (w : Catalyst n) : ∃ k, 0 < w k ∧ ∀ i, w i ≤ w k := by
  obtain ⟨j,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero (w.unit.trans_ne one_ne_zero)
  obtain ⟨k,_,hk⟩ := exists_max_image univ w ⟨j,hj⟩
  have hp := lt_of_le_of_ne (w.nonneg j) (by intro e; exact hj' (by rw [← e]; norm_num))
  exact ⟨k,hp.trans_le (hk j hj),fun i => hk i (mem_univ i)⟩

theorem ordered_product_sum (w : Catalyst n) (p : Spectrum m) (f : ℝ → ℝ) :
    ∑ i, f (branch w p i) = ∑ i, ∑ j, f (w i * √(sorted p j)) := by
  rw [sum_branch]
  exact sum_congr rfl fun i _ => (sum_sorted p (fun x => f (w i * √x))).symm

theorem first_difference (w : Catalyst n) (r p : Spectrum m)
    (he : branch w r = branch w p) (k : Fin m)
    (h : ∀ i, i < k → sorted r i = sorted p i) : sorted r k ≤ sorted p k := by
  by_contra! ht
  obtain ⟨j,hj,hj'⟩ := w.peak
  let f := fun x => if w j * √(sorted r k) ≤ x then (1:ℝ) else 0
  have hp : 0 ≤ sorted p k := p.nonneg _
  have hg := mul_lt_mul_of_pos_left (sqrt_lt_sqrt hp ht) hj
  have hs : ∀ i l, f (w i*√(sorted p l)) ≤ f (w i*√(sorted r l)) := by
    intro i l
    rcases lt_or_ge l k with hl|hl
    · rw [h l hl]
    have hl' : sorted p l ≤ sorted p k := Tuple.antitone_sortDesc p hl
    have hx := (mul_le_mul (hj' i) (sqrt_le_sqrt hl') (sqrt_nonneg _) hj.le).trans_lt hg
    unfold f
    rw [ite_eq_right (not_le.mpr hx)]
    split <;> norm_num
  have hv := (ordered_product_sum w p f).symm.trans
    ((congrArg (fun x : Fin (n*m) → ℝ => ∑ i, f (x i)) he.symm).trans (ordered_product_sum w r f))
  apply hv.not_lt
  exact sum_lt_sum (fun i _ => sum_le_sum fun l _ => hs i l)
    ⟨j,mem_univ _,sum_lt_sum (fun l _ => hs j l) ⟨k,mem_univ _,by simp [f,not_le.mpr hg]⟩⟩

theorem branch_injective (w : Catalyst n) (r p : Spectrum m) :
    branch w r = branch w p ↔ sorted r = sorted p := by
  constructor
  · intro he
    funext k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      exact le_antisymm (first_difference w r p he k ih)
        (first_difference w p r he.symm k fun i hi => (ih i hi).symm)
  · intro h
    apply ordered_ext (branch_ordered w r) (branch_ordered w p)
    intro f
    rw [ordered_product_sum,ordered_product_sum,h]

theorem cost_zero_iff (w : Catalyst n) (r p : Spectrum m) :
    cost w r p = 0 ↔ sorted r = sorted p := by
  rw [← branch_injective w,← sq_eq_zero_iff,squared_cost,
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [sq_eq_zero_iff,sub_eq_zero,mem_univ,forall_true_left,funext_iff]

theorem best_zero_iff [NeZero n] (r p : Spectrum m) :
    best n r p = 0 ↔ sorted r = sorted p := by
  obtain ⟨w,hw⟩ := best_attained (n:=n) r p
  rw [← hw,cost_zero_iff]

end Borrowing
