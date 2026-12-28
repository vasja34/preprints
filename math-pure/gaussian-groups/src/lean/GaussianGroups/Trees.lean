module

public import GaussianGroups.FlagOrder

@[expose] public section
noncomputable section
namespace GaussianGroups

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [CompleteLattice L]

def atom (i : ι) (w : ℝ) (j : ι) : ℝ := if j = i then w else 0

/-- All finite trees with their unnormalized label totals and cut functions.
    A label can occur in both subtrees. -/
inductive TreeRoot (P : ι → L) : (ι → ℝ) → (ℝ → L) → Prop
  | leaf (i : ι) (w : ℝ) (hw : 0 ≤ w) :
      TreeRoot P (atom i w) (named P (atom i w))
  | pair {m n : ι → ℝ} {F G : ℝ → L} :
      TreeRoot P m F → TreeRoot P n G → TreeRoot P (m+n) (addCuts F G)

theorem leaf_paid (i : ι) {w : ℝ} (hw : 0 ≤ w) {q : ℕ} (hq : 1 < q) :
    Paid q (atom i w) 0 (atom i w) := by
  refine ⟨le_rfl,?_,fun _ => le_rfl,?_,by simp⟩
  · intro j
    unfold atom
    split <;> simp [hw]
  have h : active (atom i w) ⊆ {i} := by
    intro j hj
    rw [active_iff,atom] at hj
    by_cases e : j = i
    · simp [e]
    simp [e] at hj
  exact lt_of_le_of_lt (Finset.card_le_card h) (by simpa)

variable {P : ι → L} {q h : ℕ} {m : ι → ℝ} {F G : ℝ → L}

theorem tree_minimum (t : TreeRoot P m F) : named P m ≤ F := by
  induction t with
  | leaf => exact le_rfl
  | pair _ _ left right => exact (named_add _ _ _).trans (add_mono left right)

/-- A common-height majorant, by induction over all weighted binary trees.
    The only assumption on the labelled family is its local splitting law. -/
theorem tree_certificate (splitP : localSplitting P h)
    (hq : 1 < q) (room : 2*(q-1) ≤ h) (r : TreeRoot P m F) :
    ∃ (c : ℝ) (u : ι → ℝ), Paid q m c u ∧ F ≤ move c (named P u) := by
  induction r with
  | leaf i w hw =>
    exact ⟨0,atom i w,leaf_paid i hw hq,fun t => by simp [move]⟩
  | pair _ _ left right =>
    obtain ⟨c,u,pc,fc⟩ := left
    obtain ⟨d,v,pd,gd⟩ := right
    obtain ⟨t,ht,few,count⟩ := select_threshold (by omega : 0 < q) (u+v)
    have sparse := sparse_sum (c := c) (d := d) splitP pc.positive pd.positive
      (merge_size pc.size pd.size room)
    refine ⟨c+d+t,trim (u+v) t,merge_paid pc pd ht few count,?_⟩
    exact ((add_mono fc gd).trans sparse).trans
      (trim_above P (fun i => add_nonneg (pc.positive i) (pd.positive i)) ht)

theorem root_le_shift (splitP : localSplitting P h) (hq : 1 < q)
    (room : 2*(q-1) ≤ h) (r : TreeRoot P m F) (s : TreeRoot P m G) :
    F ≤ move ((∑ i, m i) / q) G := by
  obtain ⟨c,u,paid,bound⟩ := tree_certificate splitP hq room r
  have pos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have cost : c ≤ (∑ i, m i) / q := by
    rw [le_div_iff₀ pos]
    have nn : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => paid.positive i
    linarith [paid.cost]
  intro t
  exact (bound t).trans ((named_mono P (sub_le_sub_left cost t)
    (show u ≤ m from paid.dominated)).trans (tree_minimum s _))

/-- No node count or depth occurs in either direction. -/
theorem all_orders (splitP : localSplitting P h) (h2 : 2 ≤ h)
    (r : TreeRoot P m F) (s : TreeRoot P m G) :
    let b := (∑ i, m i) / ((h/2+1:ℕ) : ℝ)
    F ≤ move b G ∧ G ≤ move b F :=
  ⟨root_le_shift splitP (by omega) (by omega) r s,
   root_le_shift splitP (by omega) (by omega) s r⟩

/-- Transfer from order of cuts to one scalar height in a splitting basis.
    An active coordinate has height at least the level of any cut containing it. -/
theorem read_shift {x y c : ℝ} {V : L} (fg : F ≤ move c G)
    (member : V ≤ F x) (level : ∀ z, V ≤ G z → z ≤ y) :
    x-y ≤ c := by
  have h : x-c ≤ y := level _ (member.trans (fg x))
  linarith

end GaussianGroups
