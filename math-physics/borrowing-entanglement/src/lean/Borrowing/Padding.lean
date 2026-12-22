module

public import Borrowing.RawCopies

@[expose] public section

/-! Extending both spectra to a common length leaves the cost unchanged. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n m l : ℕ}

theorem extended_nonneg {u : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i) (i : ℕ) :
    0 ≤ extended u i := by
  unfold extended
  split
  · exact hu _
  exact le_rfl

def extendSpectrum (p : Spectrum m) (h : m ≤ l) : Spectrum l :=
  ⟨fun i => extended p i,fun _ => extended_nonneg p.nonneg _,by
    simpa only [id_eq,p.unit,mul_zero,add_zero] using extended_sum p id h⟩

theorem extended_branch (w : Catalyst n) (p : Spectrum m) (h : m ≤ l) :
    branch w (extendSpectrum p h) = fun i : Fin (n*l) => extended (branch w p) i := by
  apply ordered_ext (branch_ordered w _) (fun _ _ hij => extended_monotone (branch_nonneg w p)
    (branch_ordered w p) hij)
  intro f
  rw [sum_branch,extended_sum _ f (Nat.mul_le_mul_left n h),sum_branch]
  have he (i : Fin n) : ∑ j, f (w i * √(extendSpectrum p h j)) =
      (∑ j, f (w i * √(p j))) + (l-m:ℕ)*f 0 := by
    simpa only [extendSpectrum,sqrt_zero,mul_zero] using extended_sum p (fun t => f (w i*√t)) h
  simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Nat.mul_sub,Nat.cast_mul,mul_assoc]

theorem extended_difference (a b : Fin m → ℝ) (i : ℕ) :
    extended a i - extended b i = extended (fun i => a i - b i) i := by
  unfold extended
  split <;> simp

theorem padding_cost (w : Catalyst n) (r p : Spectrum m) (h : m ≤ l) :
    cost w (extendSpectrum r h) (extendSpectrum p h) = cost w r p := by
  apply (sq_eq_sq₀ (cost_nonneg _ _ _) (cost_nonneg _ _ _)).mp
  rw [squared_cost,squared_cost,extended_branch,extended_branch]
  simp_rw [extended_difference]
  rw [extended_sum _ (fun t => t^2) (Nat.mul_le_mul_left n h)]
  simp

theorem padding_overlap (w : Catalyst n) (r p : Spectrum m) (h : m ≤ l) :
    overlap w (extendSpectrum r h) (extendSpectrum p h) = overlap w r p := by
  have he := overlap_cost w (extendSpectrum r h) (extendSpectrum p h)
  rw [padding_cost] at he
  linarith only [overlap_cost w r p,he]

theorem padding_moment (p : Spectrum m) (h : m ≤ l) (j : ℕ) :
    (∑ i, extendSpectrum p h i * (-log (extendSpectrum p h i))^j) =
    ∑ i, p i * (-log (p i))^j := by
  simpa only [extendSpectrum,zero_mul,mul_zero,add_zero] using
    extended_sum p (fun t => t*(-log t)^j) h

theorem only_entry (w : Catalyst 1) : w 0 = 1 := by
  have h := w.unit
  rw [Fin.sum_univ_one] at h
  nlinarith only [w.nonneg 0,h]

theorem single_branch (w : Catalyst 1) (p : Spectrum m) :
    branch w p = fun i => √(sorted p (finCongr (one_mul m) i)) := by
  apply ordered_ext (branch_ordered w _) (fun i j hij => sqrt_le_sqrt
    (Tuple.antitone_sortDesc p (a:=finCongr (one_mul m) i)
      (b:=finCongr (one_mul m) j) (show _ ≤ _ from hij)))
  intro f
  rw [sum_branch,Fin.sum_univ_one,only_entry]
  simp only [one_mul]
  exact ((Equiv.sum_comp (finCongr (one_mul m)) (fun i => f (√(sorted p i)))).trans
    (sum_sorted p (fun t => f (√t)))).symm

theorem rank_one_overlap (w : Catalyst 1) (r p : Spectrum m) :
    overlap w r p = ∑ i, √(sorted r i * sorted p i) := by
  rw [overlap,single_branch,single_branch]
  have he (i) : √(sorted r i * sorted p i) = √(sorted r i) * √(sorted p i) :=
    sqrt_mul (r.nonneg _) _
  simp_rw [he]
  exact Equiv.sum_comp (finCongr (one_mul m)) (fun i => √(sorted r i)*√(sorted p i))

end Borrowing
