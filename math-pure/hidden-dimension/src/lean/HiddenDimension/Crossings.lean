module

public import HiddenDimension.Masks

@[expose] public section

namespace LastCut
open Finset

variable {n : ℕ} {x a : Grid n} {r : Level n}

noncomputable def above (x : Grid n) (j : Level n) :=
  ∑ k, if j < k then row x k else 0

noncomputable def missed (x : Grid n) (j : Level n) :=
  ∑ i, ∑ k, if i < j ∧ j < k then x i k else 0

theorem Frame.missed_pos (f : Frame x) (j : Level n) : 0 ≤ missed x j := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro k _
  split
  · exact f.pos _ _
  · exact le_rfl

theorem Frame.tight (f : Frame x) (j : Level n) : missed x j = 0 ↔ Unskipped x j := by
  constructor
  · intro h i k l v
    have s (i k : Level n) :
        0 ≤ if i < j ∧ j < k then x i k else (0:ℝ) := by
      split
      · exact f.pos _ _
      · exact le_rfl
    have g := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun i _ => sum_nonneg (s := univ) (fun k _ => s i k))).mp h i (mem_univ _)
    have w := (sum_eq_zero_iff_of_nonneg (s := univ) (fun k _ => s i k)).mp g k (mem_univ _)
    rwa [ite_eq_left (And.intro l v)] at w
  · intro h
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro k _
    split
    · rename_i a
      exact h i k a.1 a.2
    · rfl

theorem Flow.resource (f : Flow x) (j : Level n) :
    missed x j = above x j + x j j - row x j := by
  let part := fun i : Level n => ∑ k, if j < k then x i k else 0
  have z : ∑ i, part i = 2 * above x j := by
    unfold part above
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases v : j < k
    · simp only [v,ite_true]
      exact f.bal _ (lt_of_le_of_lt (Fin.zero_le _) v).ne'
    · simp [v]
  have side (i : Level n) (v : j < i) : part i = row x i := by
    apply sum_congr rfl
    intro k _
    split
    · rfl
    · rename_i b
      exact (f.low _ _ (lt_of_le_of_lt (le_of_not_gt b) v)).symm
  have middle : part j = row x j - x j j := by
    unfold row part
    rw [eq_sub_iff_add_eq]
    conv_lhs => rhs;rw [← Fintype.sum_ite_eq j (fun a => x j a)]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rcases lt_trichotomy j k with v|v|v
    · simp [v,v.ne]
    · subst k; simp
    · simp [f.low _ _ v]
  have y : ∑ i, part i = missed x j + (row x j - x j j) + above x j := by
    unfold missed above
    rw [← middle]
    conv_rhs => lhs;rhs;rw [← Fintype.sum_ite_eq j part]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy i j with v|v|v
    · simp [v,v.ne',v.not_gt,part]
    · subst i; simp
    · simp [v,v.ne,v.not_gt,side i v]
  linarith

theorem Path.inherit (p : Path a r) (f : Flow x)
    (diag : ∀ i, 0 < x i i → i = r)
    (rows : ∀ i, 0 < row x i → 0 < row a i)
    (tight : ∀ i, i ≠ 0 → 0 < row a i → Unskipped x i) :
    ∀ i j, 0 < x i j → 0 < a i j := by
  intro i j h
  rcases lt_trichotomy i j with l|l|l
  · have nz := (lt_of_le_of_lt (Fin.zero_le _) l).ne'
    obtain ⟨k,b,v⟩ := p.outgoing nz (rows _ (f.child h))
    rcases lt_trichotomy i k with g|g|g
    · exact (h.ne' (tight k (lt_of_le_of_lt (Fin.zero_le _) g).ne'
        (v.trans_le (p.row_ge _ _)) i j g b)).elim
    · exact g.symm ▸ v
    · have u := p.order i (lt_of_le_of_lt (Fin.zero_le _) g).ne'
        (rows _ (h.trans_le (f.row_ge i j)))
      exact (v.ne' (u.2 k j g l)).elim
  · subst j
    rw [diag i h]
    exact p.at_root
  · exact (h.ne' (f.low _ _ l)).elim

theorem Path.force (p : Path a r) (f : Flow x) (s : ∀ i j, 0 < x i j → 0 < a i j)
    (i j : Level n) : x i j = x r r * a i j := by
  suffices h : ∀ j i, x i j = x r r * a i j from h j i
  intro k
  induction eq : n-k.val using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    have diag (j : Level n) : x j j = x r r * a j j := by
      by_cases u : j = r
      · subst j; simp [p.root]
      · have z : x j j = 0 := le_antisymm
          (le_of_not_gt fun v => by simpa [p.root,u] using s _ _ v) (f.pos _ _)
        simp [p.root,u,z]
    have roweq : row x k = x r r * row a k := by
      unfold row
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      rcases lt_trichotomy k v with l|l|l
      · have h : n-v.val < m := by
          have e : v.val ≤ n := Fin.le_last v
          rw [Fin.lt_def] at l
          omega
        exact ih _ h v rfl k
      · subst v;exact diag k
      · simp [f.low _ _ l,p.low _ _ l]
    intro u
    by_cases h : 0 < a u k
    · rcases lt_trichotomy u k with l|l|l
      · have nz := (lt_of_le_of_lt (Fin.zero_le _) l).ne'
        have col : slots x k = x u k := by
          rw [f.slots_eq k nz,sum_eq_single u]
          · exact ite_eq_left l
          · intro v _ ne
            split
            · rename_i g
              exact le_antisymm (le_of_not_gt fun b => ne (p.unique v u k g l (s v k b) h))
                (f.pos _ _)
            · rfl
          · simp
        rw [← col,p.on_column k l h,slots,slots,roweq,diag k]
        ring
      · subst u; exact diag k
      · exact (h.ne' (p.low _ _ l)).elim
    · rw [le_antisymm (le_of_not_gt h) (p.pos u k),mul_zero]
      exact le_antisymm (le_of_not_gt (h ∘ s u k)) (f.pos _ _)

end LastCut
