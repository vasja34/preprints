import SplitArithmetic.Priority

/-! If one cyclic input never receives a positive unit-modulus
answer, its path must pay for every other active residue. -/
namespace SplitArithmetic.Cost
open Finset

variable {D : Data} {H B : ℕ} {P : Program} {i j : Index D} {L : List Ask} {b : Bool}

theorem other_test (h : 1 ≤ H) (u : covers D H P B) (g : j ∈ active D H) (n : j ≠ i)
    (s : Run D.m (base (atRoot i)) P [] L b) (f : i.val ∉ prior D.m i.val L) :
    j.val ∈ (tested D.m L \ pool (atRoot i) H).image (color D.m) := by
  have y : ∃ x ∈ tested D.m L, color D.m x = j.val := by
    by_cases a : ∃ q ∈ L, hit D.m q = some j.val
    · obtain ⟨q,v,t⟩ := a
      exact ⟨(1,j.val),List.mem_toFinset.mpr (List.mem_filterMap.mpr
        ⟨q,v,hit_key t⟩),normalized j⟩
    have r : Run D.m (base (atRoot j)) P [] L b :=
      imitate s fun q v => both_miss (missed f q v) (fun w => a ⟨q,v,w⟩)
    obtain ⟨x,l⟩ := card_pos.mp (belongs.mp g)
    exact ⟨x,must_test (u j).1 (public_root j h) (starting _).2 r l,hue l⟩
  obtain ⟨x,l,e⟩ := y
  exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨l,fun t => n (Subtype.ext (e.symm.trans (hue t)))⟩,e⟩

theorem no_success (h : 1 ≤ H) (u : covers D H P B) (a : i ∈ active D H)
    (s : Run D.m (base (atRoot i)) P [] L b) (f : i.val ∉ prior D.m i.val L) :
    toll H i + ((active D H).card-1) ≤ B := by
  let X := tested D.m L \ pool (atRoot i) H
  have y : ((active D H).erase i).image Subtype.val ⊆ X.image (color D.m) := by
    intro z g
    obtain ⟨j,t,rfl⟩ := mem_image.mp g
    exact other_test h u (mem_erase.mp t).2 (mem_erase.mp t).1 s f
  have p := (card_le_card y).trans card_image_le
  rw [card_image_of_injective _ Subtype.val_injective,card_erase_of_mem a] at p
  have q : pool (atRoot i) H ⊆ tested D.m L :=
    must_test (u i).1 (public_root i h) (starting _).2 s
  rw [add_comm]
  apply le_trans (add_le_add_left p _)
  rw [toll,card_sdiff_add_card_eq_card q]
  exact (test_cost _ _).trans ((u i).2 _ (public_root i h) _ _ s)

theorem early_payment (h : 1 ≤ H) (u : covers D H P B)
    (s : Run D.m (base (atRoot i)) P [] L b) :
    toll H i + (prior D.m i.val L).card ≤ B := by
  have q : pool (atRoot i) H ⊆ tested D.m L :=
    must_test (u i).1 (public_root i h) (starting _).2 s
  have y : (prior D.m i.val L).image (Prod.mk (1:ℕ)) ⊆ tested D.m L \ pool (atRoot i) H := by
    intro x g
    obtain ⟨z,t,rfl⟩ := mem_image.mp g
    exact mem_sdiff.mpr ⟨first_tests t,fun r => (listed.mp r).1.ne_one rfl⟩
  have p := card_le_card y
  rw [card_image_of_injective _ (by intro a b g;exact (Prod.mk.inj g).2)] at p
  rw [add_comm]
  apply le_trans (add_le_add_left p _)
  rw [toll,card_sdiff_add_card_eq_card q]
  exact (test_cost _ _).trans ((u i).2 _ (public_root i h) _ _ s)

theorem hidden_lower (h : 1 ≤ H) (u : covers D H P B) : budget (active D H) H ≤ B := by
  have y (j : Index D) := ((u j).1 _ (public_root j h)).1
  choose L b s using y
  let pre (j : Index D) := prior D.m j.val (L j)
  apply Finset.sup_le_iff.mpr
  intro i a
  let A := heavy (active D H) H i
  by_cases f : ∀ j ∈ A, j.val ∈ pre j
  · obtain ⟨j,t,z⟩ := exists_max_image A (fun j => (pre j).card) ⟨i,principal H a⟩
    have e : A.image Subtype.val ⊆ pre j := by
      intro x r
      obtain ⟨l,g,rfl⟩ := mem_image.mp r
      rcases nested (s l) (s j) with v | v
      · exact v (f l g)
      rw [show pre j = pre l from eq_of_subset_of_card_le v (z l g)]
      exact f l g
    have p := card_le_card e
    rw [card_image_of_injective _ Subtype.val_injective] at p
    exact le_trans (Nat.add_le_add (mem_filter.mp t).2 ((min_le_left _ _).trans p))
      (early_payment h u (s j))
  push Not at f
  obtain ⟨j,t,n⟩ := f
  exact le_trans (Nat.add_le_add (mem_filter.mp t).2 (min_le_right _ _))
    (no_success h u (mem_filter.mp t).1 (s j) n)

end SplitArithmetic.Cost
