module

public import SmithLayers.Original

@[expose] public section
namespace SmithLayers
open Finset Pascal
variable {G : Type*} [AddCommGroup G]

noncomputable def topTags (r : ℕ) := tags (2*r) r \ tags (2*r) (r-1)

theorem free_count (r : ℕ) : (topTags r).card = (2*r).choose r - (2*r).choose (r-1) := by
  have a : tags (2*r) (r-1) ⊆ tags (2*r) r := by
    intro T h
    obtain ⟨u,g,c⟩ := is_tag.mp h
    exact is_tag.mpr ⟨u,g,by omega⟩
  rw [topTags,card_sdiff_of_subset a,tag_count le_rfl,tag_count (by omega)]

noncomputable def prescribed (r : ℕ) (x : G) (f : ℕ → G) (free : ↥(topTags r) → G)
    (T : ↥(tags (2*r) r)) :=
  if h : T.val ∈ topTags r then free ⟨T.val,h⟩
  else if T.val=∅ then x else -f T.val.card

theorem parameterize [Fintype G] (r : ℕ) (x : G) (f : ℕ → G) (free : ↥(topTags r) → G) :
    ∃! X : ↥(layer (2*r) r) → G,
      moment (2*r) r (extend X) ∅ = x ∧ pivots r (moment (2*r) r (extend X)) f ∧
      ∀ T : ↥(topTags r), moment (2*r) r (extend X) T.val = free T := by
  have iff_eq (X : ↥(layer (2*r) r) → G) :
      (moment (2*r) r (extend X) ∅ = x ∧ pivots r (moment (2*r) r (extend X)) f ∧
      ∀ T : ↥(topTags r), moment (2*r) r (extend X) T.val = free T) ↔
      coordinates X = prescribed r x f free := by
    constructor
    · rintro ⟨a,b,c⟩
      funext T
      unfold coordinates prescribed
      split
      · exact c ⟨T.val,by assumption⟩
      · rename_i h
        have t : T.val ∈ tags (2*r) (r-1) :=
          by_contra (fun v => h (mem_sdiff.mpr ⟨T.property,v⟩))
        obtain ⟨s,g,e⟩ := is_tag.mp t
        split
        · rename_i u
          rwa [u]
        · rename_i ne
          have q := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
          exact b _ s g q (by omega)
    · intro a
      have k (T : Mask) (t : T ∈ tags (2*r) (r-1)) :
          moment (2*r) r (extend X) T = if T=∅ then x else -f T.card := by
        obtain ⟨s,g,e⟩ := is_tag.mp t
        have u := congrFun a ⟨T,is_tag.mpr ⟨s,g,by omega⟩⟩
        have v : T ∉ topTags r := fun j => (mem_sdiff.mp j).2 t
        simpa [coordinates,prescribed,v] using u
      refine ⟨by simpa using k ∅ (is_tag.mpr ⟨empty_subset _,good_empty,by simp⟩),?_,?_⟩
      · intro T s g p q
        simpa [ne_empty_iff_nonempty.mpr (card_pos.mp p)] using k T (is_tag.mpr ⟨s,g,by omega⟩)
      · intro T
        have u := congrFun a ⟨T.val,(mem_sdiff.mp T.property).1⟩
        simpa [coordinates,prescribed,T.property] using u
  have q := integral_coordinates (G:=G) (n:=2*r) (d:=r) le_rfl
  obtain ⟨X,e⟩ := q.2 (prescribed r x f free)
  exact ⟨X,(iff_eq X).mpr e, fun Y a => q.1 (((iff_eq Y).mp a).trans e.symm)⟩

theorem small_two (x y z : G) :
    relations 1 x y z ↔ 2 • (x+2 • y-4 • z) = 0 := by
  have equiv : topRow 1 1 x y z ↔ 2 • (x+2 • y-4 • z) = 0 := by
    change 2 • x + 4 • y = 8 • z ↔ _
    rw [← sub_eq_zero]
    have e : 2 • x + 4 • y - 8 • z = 2 • (x+2 • y-4 • z) := by abel
    rw [e]
  rw [← equiv]
  exact ⟨fun h => h.1 1 (by decide) le_rfl,fun h => ⟨fun t p q => by
    obtain rfl : t=1 := by omega
    exact h,fun _ _ _ _ _ => by omega⟩⟩

theorem small_three (x y z : G) :
    relations 2 x y z ↔ 3 • (x-10 • z) = 0 ∧ 3 • (y-z) = 0 := by
  have e : relations 2 x y z ↔ (3 • x + 15 • y = 45 • z) ∧
      (3 • x + 6 • y = 36 • z) ∧ (5 • y = 2 • y + 3 • z) := by
    change _ ↔ topRow 2 1 x y z ∧ topRow 2 2 x y z ∧ lowRow 2 1 1 y z
    constructor
    · exact fun h => ⟨h.1 1 (by decide) (by decide),h.1 2 (by decide) le_rfl,
        h.2 1 1 (by decide) (by decide) le_rfl⟩
    · rintro ⟨a,b,c⟩
      constructor
      · intro t p q
        rcases (show t=1 ∨ t=2 by omega) with rfl|rfl <;> assumption
      · intro t k p q v
        obtain rfl : t=1 := by omega
        obtain rfl : k=1 := by omega
        exact c
  rw [e,← sub_eq_zero,← sub_eq_zero (a:=3 • x+6 • y),← sub_eq_zero (a:=5 • y)]
  have w : 5 • y - (2 • y + 3 • z) = 3 • (y-z) := by abel
  have a : 3 • x + 15 • y - 45 • z = 3 • (x-10 • z) + 5 • (3 • (y-z)) := by abel
  have b : 3 • x + 6 • y - 36 • z = 3 • (x-10 • z) + 2 • (3 • (y-z)) := by abel
  rw [a,b,w]
  constructor
  · rintro ⟨h,_,k⟩
    exact ⟨by simpa [k] using h,k⟩
  · rintro ⟨h,k⟩
    simp [h,k]
end SmithLayers
