module

public import SmithEntropy.Inventory

@[expose] public section
noncomputable section

/-! Stack the occupied layers at the left of each row. Multiplying down the columns gives a divisibility-ordered cyclic presentation. -/

namespace SmithEntropy.Layers

open Function Finset
variable {B r : ℕ} {x y : Profile}

def strip (x : Profile) (i : ℕ) : Profile := fun q => if i < x q then 1 else 0

def factor (B : ℕ) (x : Profile) (i : ℕ) := cost (strip x i) (grid B)
def factors (B r : ℕ) (x : Profile) (i : Fin r) := factor B x i.val

instance factors_pos (B r : ℕ) (x : Profile) (i : Fin r) : NeZero (factors B r x i) :=
  ⟨(cost_pos _ _).ne'⟩

theorem divisibility (B : ℕ) (x : Profile) (i j : ℕ) (h : i ≤ j) :
    factor B x j ∣ factor B x i := by
  unfold factor cost
  apply prod_dvd_prod_of_dvd
  intro q _
  apply pow_dvd_pow
  unfold strip
  split <;> split <;> omega

theorem count_initial {m : ℕ} (h : m ≤ r) :
    (∑ i : Fin r, if i.val < m then 1 else 0) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then 1 else (0:ℕ)),←card_filter,
    show (range r).filter (fun i => i < m) = range m by
      ext; simp only [mem_filter,mem_range];omega,card_range]

theorem total_factors (h : Valid B r x) :
    ∏ i, factors B r x i = order B x := by
  unfold factors factor cost order
  rw [prod_comm]
  apply prod_congr rfl
  intro q _
  simp only [charge,strip,prod_pow_eq_pow_sum,count_initial (h.width q)]

def cells (B : ℕ) (x : Profile) (i : ℕ) (p : Prime) :=
  (grid B).filter (fun q => q.1 = p ∧ i < x q)

theorem value_factor (B : ℕ) (x : Profile) (i : ℕ) (p : Prime) :
    (factor B x i).factorization p.val = (cells B x i p).card := by
  rw [factor,value_cost,cells,card_filter]
  apply sum_congr rfl
  intro q _
  by_cases e : q.1 = p <;> simp [strip,e]

theorem reached (h : Valid B r x) (i : ℕ) (p : Prime) (k : ℕ) :
    k < (factor B x i).factorization p.val ↔ i < x (p,k) := by
  rw [value_factor]
  constructor
  · intro more
    by_contra e
    have a : cells B x i p ⊆ takes p k := by
      rintro ⟨l,j⟩ hj
      obtain ⟨_,hl,r⟩ := mem_filter.mp hj
      rw [mem_takes]
      refine ⟨hl,?_⟩
      change l = p at hl
      subst l
      by_contra bad
      exact e (r.trans_le (h.down p (le_of_not_gt bad)))
    exact more.not_ge ((card_le_card a).trans_eq (takes_card _ _))
  · intro yes
    have a : takes p (k+1) ⊆ cells B x i p := by
      rintro ⟨l,j⟩ hj
      obtain ⟨e,b⟩ := (mem_takes ..).mp hj
      change l = p at e
      subst l
      have v := yes.trans_le (h.down p (show j ≤ k from Nat.le_of_lt_succ b))
      exact mem_filter.mpr ⟨h.visible (Nat.zero_le i |>.trans_lt v),rfl,v⟩
    exact Nat.lt_of_succ_le ((takes_card p (k+1)).symm.le.trans (card_le_card a))

theorem synthesized (h : Valid B r x) : levels (factors B r x) = x := by
  ext1 ⟨p,k⟩
  simp only [levels,factors,reached h]
  exact count_initial (h.width _)

theorem recover_group (h : Valid B r x) :
    layer (GroupOf (factors B r x)) = x ∧ Nat.card (GroupOf (factors B r x)) = order B x := by
  rw [read_levels,synthesized h,size_of_group,total_factors h]
  exact ⟨rfl,rfl⟩

end SmithEntropy.Layers
