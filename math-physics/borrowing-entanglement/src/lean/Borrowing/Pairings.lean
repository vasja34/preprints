module

public import Borrowing.Equality

@[expose] public section

/-! An arbitrary matching in the original product labels bounds the sorted loss. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ}

def productEntry (w : Catalyst n) (p : Spectrum m) (l : Fin n × Fin m) :=
  w l.1 * √(p l.2)

def label (w : Catalyst n) (p : Spectrum m) :=
  (Tuple.sortDesc (product w p)).trans finProdFinEquiv.symm

theorem branch_label (w : Catalyst n) (p : Spectrum m) (i : Fin (n*m)) :
    branch w p i = productEntry w p (label w p i) := rfl

theorem sorted_by (w : Catalyst n) (p : Spectrum m) (e : Fin (n*m) ≃ Fin n × Fin m) :
    sorted (productEntry w p ∘ e) = branch w p := by
  apply ordered_ext (Tuple.antitone_sortDesc _) (branch_ordered w p)
  intro f
  change ∑ i, f (sorted (productEntry w p ∘ e) i) = _
  rw [sum_sorted]
  simp only [Function.comp_apply,branch_label]
  exact (Equiv.sum_comp e (f ∘ productEntry w p)).trans (Equiv.sum_comp (label w p) (f ∘ productEntry w p)).symm

theorem pairing_le (w : Catalyst n) (p r : Spectrum m) (σ : Equiv.Perm (Fin n × Fin m)) :
    cost w p r ^ 2 ≤ ∑ i, ∑ j, (productEntry w p (i,j)-productEntry w r (σ (i,j)))^2 := by
  let e := (finProdFinEquiv (m:=n) (n:=m)).symm
  have hp : ∀ i, 0 ≤ (productEntry w p ∘ e) i := fun i => mul_nonneg (w.nonneg _) (sqrt_nonneg _)
  have hr : ∀ i, 0 ≤ (productEntry w r ∘ e.trans σ) i := fun i => mul_nonneg (w.nonneg _) (sqrt_nonneg _)
  have h := sorting_contraction hp hr
  rw [sorted_by,sorted_by] at h
  rw [squared_cost]
  apply h.trans
  exact ((Equiv.sum_comp e (fun l => (productEntry w p l-productEntry w r (σ l))^2)).trans
    (Fintype.sum_prod_type _)).le

theorem closest_entry (w : Catalyst n) (p r : Spectrum m)
    (h : ∀ i j, (productEntry w p i-productEntry w r i)^2 ≤ (productEntry w p i-productEntry w r j)^2) :
    cost w p r ^ 2 = ∑ i, ∑ j, (productEntry w p (i,j)-productEntry w r (i,j))^2 := by
  apply le_antisymm (pairing_le w p r (Equiv.refl _))
  rw [squared_cost]
  have he := (Equiv.sum_comp (label w p) (fun l => (productEntry w p l-productEntry w r l)^2)).trans
    (Fintype.sum_prod_type _)
  simp only [Equiv.refl_apply]
  rw [← he]
  exact sum_le_sum fun i _ => h _ (label w r i)

end Borrowing
