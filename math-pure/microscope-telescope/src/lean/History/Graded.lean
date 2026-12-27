module

public import History.ArraySpace

@[expose] public section

/-! In the finite model use k copies of the field array. All bands
start from the same marks. Only one contains the common column.
This realizes the local window laws, without an identification of the
entire integral quotient with a vector space. -/
namespace History
noncomputable section

theorem suffix_grows {F : Type} [Lattice F] [OrderTop F] (coord : Row → F) (rs : List Row) :
    Monotone (fun i => meet coord (rs.drop i)) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < rs.length
  · rw [List.drop_eq_getElem_cons h, meet]
    exact inf_le_right
  · simp [List.drop_eq_nil_of_le (le_of_not_gt h),
      List.drop_eq_nil_of_le ((le_of_not_gt h).trans (Nat.le_succ i))]

variable {E F : Type} [Lattice E] [OrderTop E] [Lattice F] [BoundedOrder F]
    {d : Measure E} {u : Row → E} (f : FieldRows d u F)

def graded (rs : List Row) {k : ℕ} (hk : 0 < k)
    (step : ∀ i, f.rank (meet f.coord (rs.drop (i+1))) - f.rank (meet f.coord (rs.drop i)) =
      match rs[i]? with | some r => 1 - d.d (u r) | none => 0) :
    Window f (Fin k → F) k rs where
  mass a := ∑ j, f.rank (a j)
  modular a b := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => f.modular (a j) (b j)
  filled i _ := meet f.coord (rs.drop i)
  grows := fun _ _ h _ => suffix_grows f.coord rs h
  step i := by
    dsimp only
    rw [← Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact congrArg (fun z => (k : ℝ) * z) (step i)
  band j := if j = ⟨0,hk⟩ then ⊤ else ⊥
  column j := if j = ⟨0,hk⟩ then f.diag ⊤ else ⊥
  inside j := by dsimp; split <;> simp
  transfer i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨0,hk⟩ : Fin k)]
    · simp
    · intro j _ h
      simp [h]
    · simp

section
open Module
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module Scalar V]
    [FiniteDimensional Scalar V] (v : ι → ℝ)
    {d : Measure (ι → Submodule Scalar V)}
    (dims : ∀ a, d.d a = ∑ i, v i * (finrank Scalar (a i) : ℝ))
    (s : Row → ι → Submodule Scalar V)

theorem panel_step (J : Panel) (i : ℕ) :
    let f := fieldArray v dims s
    f.rank (meet f.coord ((rows J).drop (i+1))) - f.rank (meet f.coord ((rows J).drop i)) =
      match (rows J)[i]? with | some r => 1 - d.d (s r) | none => 0 := by
  by_cases h : i < (rows J).length
  · have nd : (rows J).Nodup := by cases J <;> decide
    have tail := nd.sublist (List.drop_sublist i _)
    rw [List.drop_eq_getElem_cons h, List.nodup_cons] at tail
    rw [List.drop_eq_getElem_cons h, List.getElem?_eq_getElem h]
    exact coord_increment v dims s _ _ tail.1
  · have le := le_of_not_gt h
    simp [List.drop_eq_nil_of_le le, List.drop_eq_nil_of_le (le.trans (Nat.le_succ i)),
      List.getElem?_eq_none le]

def finiteRun {p : ℝ} (c : Cuts d p) : Run d p where
  cuts := c
  F := MarkArray ι V
  f := fieldArray v dims c.u
  B _ k := Fin k → MarkArray ι V
  window J _ hk := graded _ _ hk (panel_step v dims c.u J)

end

variable {α : Type} [Fintype α] {v : α → ℝ} {l : α → Label}
    (m : Matching v l) (total : ∑ i, v i = 1)

def gradedRun {p : ℝ} (c : Cuts (planes m total) p) : Run (planes m total) p :=
  finiteRun (fun i => m.weight i / 2) (d := planes m total) (by
    intro a
    change weightedDim m a = _
    unfold weightedDim
    refine Finset.sum_congr rfl fun i _ => ?_
    ring) c

variable {p t : ℝ} {w : Weights} (law : Joint p t w)
    (a : Matching (axisWeight w p) label)

def gradedPair (u : Bool) : Pair (planes a (axis_total law)) (sizeAt p u) where
  A := gradedRun a (axis_total law) (exactCuts law a true u)
  B := gradedRun a (axis_total law) (exactCuts law a false u)
  chart := exactSplit law a u

def gradedBase : Baseline (planes a (axis_total law)) :=
  ⟨gradedPair law a false, exactComparison law a⟩

/-- The two triple ranks and all windows now follow from the table. -/
theorem attained (law : Joint p t w) (hp : 0 ≤ p) (half : p ≤ 1/2) :
    let a := axisMatching law hp half
    let S := gradedBase law a
    let T := gradedPair law a true
    triple S.B.cuts = 1/6 ∧ triple T.B.cuts = t :=
  ⟨exact_triple law (axisMatching law hp half) false false,
   exact_triple law (axisMatching law hp half) false true⟩

end
end History
