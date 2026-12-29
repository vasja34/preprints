module

public import HiddenDimension.Opposites

@[expose] public section

namespace Atoms
open Module Submodule Opposite
variable {n : ℕ}
abbrev Counts (n : ℕ) := Fin n → Fin n → ℕ
abbrev Atom (m : Counts n) := Σ i, Σ j, Fin (m i j)

def Legal (r : ℕ) (m : Counts n) : Prop :=
  (∀ i j, j < i → m i j = 0) ∧
  (∀ j, (∑ i, m i j) ≤ r * ∑ k, m j k)

variable (K : Type*) [Field K] (m : Counts n)

noncomputable def block (p : Fin n → Fin n → Prop) : Submodule K (Atom m → K) :=
  Pi.spanSubset K {x | p x.1 x.2.1}

noncomputable def lose (i : ℕ) := block K m (fun a _ => i ≤ a.val)
noncomputable def gain (j : ℕ) := block K m (fun _ b => b.val < j)

theorem block_le {p q : Fin n → Fin n → Prop} (h : ∀ a b, p a b → q a b) :
    block K m p ≤ block K m q := by
  intro f hf
  exact Pi.mem_spanSubset_iff.mpr fun x hx =>
    Pi.mem_spanSubset_iff.mp hf x (fun t => hx (h _ _ t))

theorem cap_block (p q : Fin n → Fin n → Prop) :
    block K m p ⊓ block K m q = block K m (fun a b => p a b ∧ q a b) := by
  apply le_antisymm _ (le_inf (block_le K m fun _ _ h => h.1) (block_le K m fun _ _ h => h.2))
  intro f h
  apply Pi.mem_spanSubset_iff.mpr
  intro x hx
  by_cases u : p x.1 x.2.1
  · exact Pi.mem_spanSubset_iff.mp h.2 x (fun v => hx ⟨u,v⟩)
  · exact Pi.mem_spanSubset_iff.mp h.1 x u

theorem block_dim (p : Fin n → Fin n → Prop) [∀ a b, Decidable (p a b)] :
    finrank K (block K m p) = ∑ a, ∑ b, if p a b then m a b else 0 := by
  unfold block
  rw [Pi.dim_spanSubset,Set.ncard_eq_toFinset_card',Set.toFinset_ofPred,Finset.card_filter]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : p a b <;> simp [h]

theorem prescribed {r : ℕ} (l : Legal r m) :
    Prescribed n (lose K m) (gain K m) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact top_unique (fun _ _ => Pi.mem_spanSubset_iff.mpr (fun _ h => (h (Nat.zero_le _)).elim))
  · apply bot_unique
    intro f h
    change f = 0
    funext x
    exact Pi.mem_spanSubset_iff.mp h x (not_le.mpr x.1.isLt)
  · apply bot_unique
    intro f h
    change f = 0
    funext x
    exact Pi.mem_spanSubset_iff.mp h x (Nat.not_lt_zero _)
  · exact top_unique (fun _ _ =>
      Pi.mem_spanSubset_iff.mpr (fun x h => (h x.2.1.isLt).elim))
  · exact fun _ _ => ⟨block_le K m (fun _ _ h => Nat.le_of_succ_le h),
        block_le K m (fun _ _ h => Nat.lt_succ_of_lt h)⟩
  · intro i _
    apply disjoint_def.mpr
    intro f h g
    funext x
    by_cases b : x.2.1.val < i
    · apply Pi.mem_spanSubset_iff.mp g x
      intro t
      have u := l.1 x.1 x.2.1 (show x.2.1 < x.1 from Nat.lt_of_lt_of_le b t)
      exact (Nat.not_lt_zero _) (x.2.2.isLt.trans_eq u)
    · exact Pi.mem_spanSubset_iff.mp h x b

theorem drop_row (i : Fin n) : finrank K (lose K m i) =
    finrank K (lose K m (i.val+1)) + ∑ j, m i j := by
  unfold lose
  rw [block_dim,block_dim]
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq i (fun a => ∑ b, m a b)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases q : i = a
  · subst a
    simp
  · by_cases e : i.val ≤ a.val
    · have u : i.val+1 ≤ a.val := by omega
      simp [u,e,q]
    · have u : ¬ i.val+1 ≤ a.val := by omega
      simp [u,e,q]

theorem add_col (j : Fin n) : finrank K (gain K m (j.val+1)) =
    finrank K (gain K m j) + ∑ i, m i j := by
  unfold gain
  rw [block_dim,block_dim,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq j (m i)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> omega

theorem admissible {r : ℕ} (l : Legal r m) :
    capacity r n (lose K m) (gain K m) := by
  intro j hj
  let i : Fin n := ⟨j,hj⟩
  change finrank K (gain K m (i.val+1)) ≤ finrank K (gain K m i.val) +
    r * (finrank K (lose K m i.val) - finrank K (lose K m (i.val+1)))
  rw [add_col,drop_row,Nat.add_sub_cancel_left]
  exact Nat.add_le_add_left (l.2 i) _

end Atoms
