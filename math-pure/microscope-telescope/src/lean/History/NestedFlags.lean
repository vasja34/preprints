module

public import History.FourSpace

@[expose] public section

/-! The two channels of the stronger example use the same X, Y and reference.
All four positive labels have product pair ranks between either two levels. -/
namespace History
noncomputable section
open Row

def fourMark (b u : Bool) : Row → FourSpace
  | ref => shared
  | x => blocks (tileX u)
  | y => blocks (tileY u)
  | z => if b then separate u else blocks (tileZ u)

theorem four_nested (b : Bool) (r : Row) : fourMark b true r ≤ fourMark b false r := by
  intro s
  cases r with
  | ref => exact le_rfl
  | x => exact part_le (tile_nested s.1).1
  | y => exact part_le (tile_nested s.1).2.1
  | z =>
    cases b
    · exact part_le (tile_nested s.1).2.2
    · exact part_le (side_restrictions s.2.1 s.2.2.1).2

theorem four_shared (u v a b : Bool) :
    fourMark a u ref = fourMark b v ref ∧ fourMark a u x = fourMark b u x ∧
    fourMark a u y = fourMark b u y := ⟨rfl,rfl,rfl⟩

variable (c : Calibrated)

theorem block_volume (f : Tile → Code) (a b d : Level → Bool)
    (h : ∀ s, partCount (f s) = tallyBox a b d s) :
    (fourMeasure c).d (blocks f) = volume c.w a b d := by
  rw [block_rank, ← recover_box c.law]
  exact Finset.sum_congr rfl fun s _ => by rw [h]

theorem block_singles (u : Bool) :
    (fourMeasure c).d (blocks (tileX u)) = sizeAt c.p u ∧
    (fourMeasure c).d (blocks (tileY u)) = sizeAt c.p u ∧
    (fourMeasure c).d (blocks (tileZ u)) = sizeAt c.p u := by
  refine ⟨?_,?_,?_⟩
  · rw [block_volume c _ _ _ _ (fun s => (tile_single s u).1),volume_pair c.law,
      marginal_size,marginal_total,mul_one]
  · rw [block_volume c _ _ _ _ (fun s => (tile_single s u).2.1),volume_pair c.law,
      marginal_size,marginal_total,one_mul]
  · rw [block_volume c _ _ _ _ (fun s => (tile_single s u).2.2),volume_rotate,volume_pair c.law,
      marginal_size,marginal_total,one_mul]

theorem block_pairs (u v : Bool) :
    (fourMeasure c).d (blocks (tileX u) ⊓ blocks (tileY v)) = sizeAt c.p u * sizeAt c.p v ∧
    (fourMeasure c).d (blocks (tileX u) ⊓ blocks (tileZ v)) = sizeAt c.p u * sizeAt c.p v ∧
    (fourMeasure c).d (blocks (tileY u) ⊓ blocks (tileZ v)) = sizeAt c.p u * sizeAt c.p v := by
  refine ⟨?_,?_,?_⟩
  · rw [block_meet, block_volume c _ _ _ _ (fun s => (tile_pairs s u v).1),
      volume_pair c.law,marginal_size,marginal_size]
  · rw [block_meet, block_volume c _ _ _ _ (fun s => (tile_pairs s u v).2.1),
      volume_rotate,volume_rotate c.w allLevels,volume_pair c.law,marginal_size,marginal_size,mul_comm]
  · rw [block_meet, block_volume c _ _ _ _ (fun s => (tile_pairs s u v).2.2),
      volume_rotate,volume_pair c.law,marginal_size,marginal_size]

theorem mixed_four (u v : Bool) :
    let d := fourMeasure c
    (∀ b, d.d (fourMark b u x ⊓ fourMark b v y) = sizeAt c.p u * sizeAt c.p v ∧
       d.d (fourMark b u x ⊓ fourMark b v z) = sizeAt c.p u * sizeAt c.p v ∧
       d.d (fourMark b u y ⊓ fourMark b v z) = sizeAt c.p u * sizeAt c.p v) ∧
    d.d (fourMark false u z ⊓ fourMark true v z) = sizeAt c.p u * sizeAt c.p v := by
  refine ⟨fun b => ?_,?_⟩
  · cases b
    · exact block_pairs c u v
    · refine ⟨(block_pairs c u v).1,?_,?_⟩
      · simp [fourMark,separate_block,(block_singles c u).1]
      · simp [fourMark,separate_block,(block_singles c u).2.1]
  · simp [fourMark,separate_block,(block_singles c u).2.2]

theorem twin_xz (u : Bool) :
    (fourMeasure c).d (shared ⊓ blocks (tileX u)) = 0 ∧
    (fourMeasure c).d (shared ⊓ blocks (tileZ u)) = 0 := by
  rw [twin_block,twin_block]
  exact ⟨Finset.sum_eq_zero fun i _ => by simp [(twin_restrictions i u).1],
    Finset.sum_eq_zero fun i _ => by simp [(twin_restrictions i u).2.1]⟩

theorem twin_y (u : Bool) :
    (fourMeasure c).d (shared ⊓ blocks (tileY u)) = sizeAt c.p u / 2 := by
  rw [← (block_singles c u).2.1,block_rank,twin_block,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (twin_restrictions i u).2.2, Nat.cast_mul, Nat.cast_ofNat]
  ring

def fourCuts (b u : Bool) : Cuts (fourMeasure c) (sizeAt c.p u) where
  u := fourMark b u
  single r := by
    cases r with
    | ref => exact twin_size c
    | x => exact (block_singles c u).1
    | y => exact (block_singles c u).2.1
    | z => cases b
           · exact (block_singles c u).2.2
           · exact separate_rank c u
  rx := (twin_xz c u).1
  rz := by
    cases b
    · exact (twin_xz c u).2
    · exact twin_separate c u
  ry := twin_y c u
  xy := ((mixed_four c u u).1 b).1.trans (sq _).symm
  xz := ((mixed_four c u u).1 b).2.1.trans (sq _).symm
  yz := ((mixed_four c u u).1 b).2.2.trans (sq _).symm

theorem tilted_triple (u : Bool) : triple (fourCuts c false u) = if u then c.t else 1/6 := by
  change (fourMeasure c).d (blocks (tileX u) ⊓ (blocks (tileY u) ⊓ blocks (tileZ u))) = _
  rw [block_meet,block_meet,block_volume c _ _ _ _ (fun s => tile_triple s u),volume_flag c.law]

theorem complement_y (u : Bool) :
    (fourMeasure c).d (blocks (otherX u) ⊓ blocks (tileY u)) +
    (fourMeasure c).d (blocks (tileX u) ⊓ blocks (tileY u)) =
    (fourMeasure c).d (blocks (tileY u)) := by
  rw [block_meet,block_meet,block_rank,block_rank,block_rank,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_add,← Nat.cast_add,(tile_opposite s u).2]

def fourSplit (u : Bool) : Split (fourCuts c true u) where
  other := blocks (otherX u)
  opp := by
    change (fourMeasure c).d (blocks (tileX u) ⊓ blocks (otherX u)) = _
    rw [block_meet,block_rank]
    exact Finset.sum_eq_zero fun s _ => by simp [(tile_opposite s u).1]
  plus := by
    change _ ≤ (fourMeasure c).d (blocks (tileY u) ⊓ separate u ⊓ blocks (tileX u))
    rw [inf_comm,← inf_assoc,block_meet,separate_block,← block_meet,(block_pairs c u u).1,sq]
  minus := by
    change _ ≤ (fourMeasure c).d (blocks (tileY u) ⊓ separate u ⊓ blocks (otherX u))
    rw [inf_comm,← inf_assoc,block_meet,separate_block,← block_meet]
    have a := complement_y c u
    rw [(block_singles c u).2.1,(block_pairs c u u).1] at a
    rw [eq_sub_of_add_eq a]
    exact le_of_eq (by ring)

end
end History
