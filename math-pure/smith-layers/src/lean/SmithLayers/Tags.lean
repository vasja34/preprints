module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace SmithLayers
open Finset
abbrev Mask := Finset ℕ
abbrev layer (n d : ℕ) := (range n).powersetCard d

/-- Every prefix contains at most half as many marks as positions.
    Positions begin at zero. -/
def good (T : Mask) : Prop :=
  ∀ U ⊆ T, ∀ i, U ⊆ range i → 2 * U.card ≤ i

variable {T S : Mask} {n d : ℕ}

theorem good_empty : good ∅ := by
  intro U e i _
  simp [subset_empty.mp e]

theorem hereditary (t : good T) (s : S ⊆ T) : good S :=
  fun U h => t U (h.trans s)

theorem append_good (ht : good T) (b : 2*(T.card+1) ≤ n+1) :
    good (insert n T) := by
  intro U u i h
  by_cases e : n ∈ U
  · have m := mem_range.mp (h e)
    have c := (card_le_card u).trans (card_insert_le n T)
    omega
  · exact ht U (fun x hx => (mem_insert.mp (u hx)).resolve_left
      (fun k => e (k ▸ hx))) i h

noncomputable def tags (n d : ℕ) : Finset Mask := by
  classical
  exact (range n).powerset.filter (fun T => good T ∧ T.card ≤ d)

theorem is_tag : T ∈ tags n d ↔ T ⊆ range n ∧ good T ∧ T.card ≤ d := by
  classical
  simp [tags]

theorem none_last (e : T ⊆ range n) : n ∉ T :=
  fun h => (Nat.lt_irrefl n) (mem_range.mp (e h))

theorem insert_injective {C : Finset Mask} (h : ∀ T ∈ C, T ⊆ range n) :
    Set.InjOn (insert n : Mask → Mask) ↑C := by
  intro U u V v e
  simpa [none_last (h U u),none_last (h V v)] using congrArg (fun t => erase t n) e

theorem apart {C D : Finset Mask} (h : ∀ T ∈ C, T ⊆ range n) :
    Disjoint C (D.image (insert n)) := by
  rw [disjoint_left]
  intro U u v
  obtain ⟨T,_,rfl⟩ := mem_image.mp v
  exact none_last (h _ u) (mem_insert_self _ _)

theorem split_tags (b : 2*(d+1) ≤ n+1) :
    tags (n+1) (d+1) = tags n (d+1) ∪ (tags n d).image (insert n) := by
  ext U
  rw [mem_union,mem_image,is_tag,is_tag,range_add_one]
  constructor
  · rintro ⟨h,g,c⟩
    by_cases e : n ∈ U
    · right
      exact ⟨U.erase n,is_tag.mpr ⟨subset_insert_iff.mp h,hereditary g (erase_subset _ _),
        by rw [card_erase_of_mem e]; omega⟩,insert_erase e⟩
    · left
      exact ⟨fun x hx => (mem_insert.mp (h hx)).resolve_left
        (fun k => e (k ▸ hx)),g,c⟩
  · rintro (⟨h,g,c⟩|⟨S,s,rfl⟩)
    · exact ⟨h.trans (subset_insert _ _),g,c⟩
    · obtain ⟨h,g,c⟩ := is_tag.mp s
      exact ⟨insert_subset_insert n h,append_good g (by omega),
        (card_insert_le _ _).trans (by omega)⟩

theorem middle_tags (e : n = 2*d+1) : tags n (d+1) = tags n d := by
  ext T
  simp only [is_tag]
  constructor
  · rintro ⟨h,g,_⟩
    have := g T (Subset.refl _) n h
    exact ⟨h,g,by omega⟩
  · exact fun ⟨h,g,c⟩ => ⟨h,g,by omega⟩

theorem tag_count (b : 2*d ≤ n) : (tags n d).card = n.choose d := by
  induction n generalizing d with
  | zero =>
    have hd : d=0 := by omega
    subst d
    have h : tags 0 0 = {∅} := by ext; simp [is_tag]; aesop (add safe good_empty)
    simp [h]
  | succ n ih =>
    cases d with
    | zero =>
      have h : tags (n+1) 0 = {∅} := by
        ext T
        simp only [is_tag,mem_singleton]
        constructor
        · exact fun ⟨_,_,c⟩ => card_eq_zero.mp (by omega)
        · rintro rfl
          exact ⟨empty_subset _,good_empty,by simp⟩
      simp [h]
    | succ d =>
      rw [split_tags b, card_union_of_disjoint (apart (fun _ h => (is_tag.mp h).1)),
        card_image_of_injOn (insert_injective (fun _ h => (is_tag.mp h).1)),
        ih (d:=d) (by omega), Nat.choose_succ_succ, add_comm]
      by_cases c : 2*(d+1) ≤ n
      · rw [ih c]
      · rw [middle_tags (show n=2*d+1 by omega), ih (by omega),
          Nat.choose_symm_of_eq_add (show n=d+1+d by omega)]

end SmithLayers
