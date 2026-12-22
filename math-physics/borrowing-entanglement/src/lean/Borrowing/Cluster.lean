module

public import Borrowing.EndLabels

@[expose] public section

/-! A separated amplitude near the maximum, without assuming simplicity of any value. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n : ℕ} {d : ℝ}

def above (w : Catalyst n) (i : Fin n) := univ.filter fun j => w i < w j

theorem above_count {w : Catalyst n} {i j : Fin n} (h : w j < w i) :
    ((above w i).card:ℝ)+1 ≤ (above w j).card := by
  have hs : above w i ⊂ above w j := by
    apply ssubset_iff.mpr
    refine ⟨i,by simp [above],?_⟩
    intro l hl
    rcases mem_insert.mp hl with rfl|he
    · exact mem_filter.mpr ⟨mem_univ _,h⟩
    exact mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp he).2⟩
  exact_mod_cast Nat.succ_le_of_lt (card_lt_card hs)

theorem separated (w : Catalyst n) (k : Fin n) {D : ℝ} (hD : 0 ≤ D) :
    ∃ i, w k - n*D ≤ w i ∧ ∀ j, w i ≤ w j ∨ w j + D ≤ w i := by
  let _ : Nonempty (Fin n) := ⟨k⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => w i+(above w i).card*D) univ_nonempty
  have hs : ((above w i).card:ℝ) ≤ n := by
    exact_mod_cast (show (above w i).card ≤ n by
      simpa only [above,card_univ,Fintype.card_fin] using card_filter_le univ (fun j => w i < w j))
  refine ⟨i,?_,fun j => ?_⟩
  · linarith only [hi k (mem_univ _),mul_le_mul_of_nonneg_right hs hD,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (above w k).card) hD]
  rcases le_or_gt (w i) (w j) with h|h
  · exact Or.inl h
  right
  linarith only [hi j (mem_univ _),mul_le_mul_of_nonneg_right (above_count (w:=w) h) hD]

theorem peak_mass {w : Catalyst n} {k : Fin n} (hk : ∀ j, w j ≤ w k) :
    1 ≤ n*w k^2 := by
  have ht := sum_le_sum (s:=univ) fun i _ => pow_le_pow_left₀ (w.nonneg i) (hk i) 2
  simpa only [w.unit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using ht

theorem two_labels (w : Catalyst n) (p r : Spectrum 2) (k i : Fin n)
    (U V : ℝ) (hk : ∀ j, U ≤ (productEntry w p (k,0)-productEntry w r j)^2)
    (hi : ∀ j, V ≤ (productEntry w p (i,1)-productEntry w r j)^2) :
    U+V ≤ cost w r p ^ 2 := by
  let a := (label w p).symm (k,0)
  let c := (label w p).symm (i,1)
  let f := fun j => (branch w p j-branch w r j)^2
  have hac : a ≠ c := by
    intro he
    have ht := (label w p).symm.injective he
    simp at ht
  have ha : U ≤ f a := by
    unfold f a; rw [branch_label,Equiv.apply_symm_apply]; exact hk _
  have hc : V ≤ f c := by
    unfold f c; rw [branch_label,Equiv.apply_symm_apply]; exact hi _
  rw [cost_symm,squared_cost]
  have he := sum_le_sum_of_subset_of_nonneg (f:=f) (subset_univ {a,c}) (fun _ _ _ => sq_nonneg _)
  rw [sum_pair hac] at he
  exact (add_le_add ha hc).trans he

end Borrowing
