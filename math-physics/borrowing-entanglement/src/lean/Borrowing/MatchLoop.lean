module

public import Borrowing.Padding

@[expose] public section

/-! Stable product labels and finite score accumulators. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ}

theorem stable_numbering (f : Fin n → ℝ) {i j : Fin n} (h : i < j)
    (ht : sorted f i = sorted f j) : Tuple.sortDesc f i < Tuple.sortDesc f j := by
  let e := Tuple.sortDesc f
  have he := (Tuple.isStable_iff_imp f e).mp (Tuple.isStable_sortDesc f)
  have hu : e i ≤ e j := he (i:=e i) (j:=e j) ht (by simp [h.le])
  exact lt_of_le_of_ne hu (fun h' => h.ne (e.injective h'))

theorem row_major {u v : Fin n × Fin m} (h : finProdFinEquiv u < finProdFinEquiv v) :
    u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 < v.2 := by
  rw [Fin.lt_def,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val] at h
  rcases lt_trichotomy u.1 v.1 with hl|he|hg
  · exact Or.inl hl
  · rw [he] at h; exact Or.inr ⟨he,by omega⟩
  have hv := Nat.mul_le_mul_left m (show v.1.val + 1 ≤ u.1.val from hg)
  rw [Nat.mul_add,Nat.mul_one] at hv
  omega

theorem label_ties (w : Catalyst n) (p : Spectrum m) {i j : Fin (n*m)}
    (h : i < j) (ht : branch w p i = branch w p j) :
    (label w p i).1 < (label w p j).1 ∨
    (label w p i).1 = (label w p j).1 ∧ (label w p i).2 < (label w p j).2 := by
  apply row_major
  simp only [label,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact stable_numbering (product w p) h ht

def pairing (w : Catalyst n) (r p : Spectrum m) :=
  (label w r).symm.trans (label w p)

theorem pairing_at (w : Catalyst n) (r p : Spectrum m) (i) :
    pairing w r p (label w r i) = label w p i := by simp [pairing]

theorem pairing_exact (w : Catalyst n) (r p : Spectrum m) :
    ∑ i, ∑ j, (productEntry w r (i,j)-productEntry w p (pairing w r p (i,j)))^2 =
      cost w r p ^ 2 := by
  rw [← Fintype.sum_prod_type (fun l : Fin n × Fin m =>
    (productEntry w r l - productEntry w p (pairing w r p l))^2),
    ← Equiv.sum_comp (label w r) _,squared_cost]
  simp only [pairing_at,branch_label]

theorem least_pairing (w : Catalyst n) (r p : Spectrum m) :
    IsLeast {d | ∃ σ : Equiv.Perm (Fin n × Fin m),
      d = ∑ i, ∑ j, (productEntry w r (i,j)-productEntry w p (σ (i,j)))^2}
      (cost w r p ^ 2) := by
  refine ⟨⟨pairing w r p,(pairing_exact _ _ _).symm⟩,?_⟩
  rintro _ ⟨σ,rfl⟩
  exact pairing_le w r p σ

/-- One pass over the paired slots, parameterized by the contribution at a slot. -/
def accumulate (u v : Fin n → ℝ) (f : ℝ → ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => accumulate u v f k + f (extended u k) (extended v k)

theorem accumulator_prefix (u v : Fin n → ℝ) (f : ℝ → ℝ → ℝ) (k : ℕ) :
    accumulate u v f k = ∑ i ∈ range k, f (extended u i) (extended v i) := by
  induction k with
  | zero => simp [accumulate]
  | succ k ih => rw [accumulate,ih,sum_range_succ]

theorem accumulator_full (u v : Fin n → ℝ) (f : ℝ → ℝ → ℝ) :
    accumulate u v f n = ∑ i, f (u i) (v i) := by
  rw [accumulator_prefix,← Fin.sum_univ_eq_sum_range (fun i => f (extended u i) (extended v i))]
  simp only [extended_at]

theorem two_scores (w : Catalyst n) (r p : Spectrum m) :
    accumulate (branch w r) (branch w p) (· * ·) (n*m) = overlap w r p ∧
    √(accumulate (branch w r) (branch w p) (fun x y => (x-y)^2) (n*m)) = cost w r p := by
  rw [accumulator_full,accumulator_full]
  exact ⟨rfl,rfl⟩

end Borrowing
