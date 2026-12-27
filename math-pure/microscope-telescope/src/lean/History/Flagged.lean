module

public import History.Planes

@[expose] public section

/-! A common reference and two nested choices for every positive mark.
The same X and Y are literally used on both sides. -/
namespace History
noncomputable section
open Row

abbrev MarkSpace := Axis × Axis → Plane

def mark (b u : Bool) (r : Row) : MarkSpace :=
  if r = ref then fun _ => slant else selectAxes (positiveMark b u r)

theorem shared_marks (u : Bool) :
    mark true u x = mark false u x ∧ mark true u y = mark false u y ∧
    ∀ b v, mark b v ref = mark true u ref :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem nested_marks (b : Bool) (r : Row) : mark b true r ≤ mark b false r := by
  by_cases hr : r = ref
  · simp [mark,hr]
  have nested (a : Axis) : positiveMark b true r a = true → positiveMark b false r a = true := by
    cases r <;> simp [positiveMark,present] <;> intro h <;> rw [h] <;> rfl
  have le (a : Axis) : linePart (positiveMark b true r a) ≤ linePart (positiveMark b false r a) := by
    unfold linePart
    split
    · next h => simp [nested a h]
    · exact bot_le
  simp only [mark, ite_eq_right hr]
  intro i d hd
  exact ⟨le i.1 hd.1, le i.2 hd.2⟩

theorem excludes (u : Bool) {i j : Level} (opp : central j = !central i) :
    (present u i && present u j) = false := by
  cases u <;> cases i <;> cases j <;> simp_all [central,present]

variable {p t : ℝ} {w : Weights} (law : Joint p t w)
    (m : Matching (axisWeight w p) label)

def exactCuts (b u : Bool) : Cuts (planes m (axis_total law)) (sizeAt p u) where
  u := mark b u
  single r := by
    by_cases h : r = ref
    · simp only [mark, h, ite_true]
      exact slant_size m _
    · simp only [mark, ite_eq_right h, select_rank, row_mass law b u r h]
  rx := by
    apply slant_zero m (axis_total law) (positiveMark b u x)
    intro a hit
    exact excludes u (congrArg (fun l => l.2.1) (m.paired a hit))
  rz := by
    apply slant_zero m (axis_total law) (positiveMark b u z)
    intro a hit
    cases b
    · exact excludes u (congrArg (fun l => l.2.2.1) (m.paired a hit))
    · exact excludes u (congrArg (fun l => l.2.2.2) (m.paired a hit))
  ry := by
    have together (a) (hit : m.weight a ≠ 0) :
        positiveMark b u y a.1 = positiveMark b u y a.2 :=
      congrArg (present u) (congrArg Prod.fst (m.paired a hit)).symm
    exact (slant_half m _ _ together).trans (congrArg (· / 2) (row_mass law b u y (by decide)))
  xy := by simp [mark, select_meet, select_rank, xy_mass law, sq]
  xz := by simp [mark, select_meet, select_rank, xz_mass law, sq]
  yz := by simp [mark, select_meet, select_rank, yz_mass law, sq]

theorem mixed (b u v : Bool) :
    let d := planes m (axis_total law)
    d.d (mark b u x ⊓ mark b v y) = sizeAt p u * sizeAt p v ∧
    d.d (mark b u x ⊓ mark b v z) = sizeAt p u * sizeAt p v ∧
    d.d (mark b u y ⊓ mark b v z) = sizeAt p u * sizeAt p v := by
  simp [mark, select_meet, select_rank, xy_mass law, xz_mass law, yz_mass law]

theorem exact_triple (b u : Bool) : triple (exactCuts law m b u) =
    if b then sizeAt p u ^ 3 else if u then t else 1/6 := by
  change (planes m _).d (mark b u x ⊓ (mark b u y ⊓ mark b u z)) = _
  simp [mark, select_meet, select_rank, xyz_mass law]

def exactComparison : Comparison (exactCuts law m false false) (1/3) (1/18) where
  H := selectAxes auxiliary
  mass := (select_rank m _ _).trans (aux_size law)
  loss r hr := by
    change 1/3 - (planes m _).d (selectAxes auxiliary ⊓ mark false false r) ≤ 1/18
    rw [mark, ite_eq_right hr, select_meet, select_rank, aux_overlap law r hr]
    norm_num

def exactSplit (u : Bool) : Split (exactCuts law m true u) where
  other := selectAxes (fun a => !positiveMark true u x a)
  opp := by
    change (planes m _).d (selectAxes (positiveMark true u x) ⊓ _) = 0
    rw [select_meet, select_rank]
    simp [event]
  plus := by
    rw [inf_comm]
    have h := exact_triple law m true u
    simp only [triple, ite_true] at h
    rw [h]
    exact (pow_succ _ 2).symm.le
  minus := by
    let yz := fun a => positiveMark true u y a && positiveMark true u z a
    have sum : event (axisWeight w p) (fun a => yz a && !positiveMark true u x a) +
        event (axisWeight w p) (fun a => positiveMark true u x a && yz a) =
        event (axisWeight w p) yz := by
      unfold event
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : positiveMark true u x i = true <;> simp [h]
    have tot := yz_mass law true u u
    have xyz := xyz_mass law true u
    simp only [ite_true] at xyz
    change _ ≤ (planes m _).d ((selectAxes (positiveMark true u y) ⊓
      selectAxes (positiveMark true u z)) ⊓ _)
    rw [select_meet, select_meet, select_rank]
    dsimp only [yz] at sum
    linarith

end
end History
