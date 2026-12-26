module

public import SmithLayers.Ballot

@[expose] public section

noncomputable section
namespace SmithLayers.Matching

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor SmithLayers.Weighted Finset
variable {n r i j : ℕ} {S T : Mask}

def height (T : Mask) : ℕ := ∑ i ∈ T, i

namespace Arcs

/-- Swap the chosen endpoint at precisely the pairs with right end in S. -/
def ones (a : Arcs T) (S : Mask) := (T \ S) ∪ S.image a.mate

theorem disjoint_choice (a : Arcs T) (v : S ⊆ T) :
    Disjoint (T \ S) (S.image a.mate) :=
  a.disj.mono sdiff_subset (image_mono _ v)

theorem selection_size (a : Arcs T) (v : S ⊆ T) : (a.ones S).card = T.card := by
  rw [ones,card_union_of_disjoint (a.disjoint_choice v),card_image_of_injOn (a.inj.mono v),
    card_sdiff_of_subset v,Nat.sub_add_cancel (card_le_card v)]

theorem selection_sub (a : Arcs T) (h : T ⊆ range i) (v : S ⊆ T) :
    a.ones S ⊆ range i :=
  union_subset (sdiff_subset.trans h) (fun _ e => a.prefix_sub Subset.rfl h
    (mem_union_right _ (image_mono _ v e)))

theorem right_end (a : Arcs T) (v : S ⊆ T) (m : i ∈ T) :
    i ∈ a.ones S ↔ i ∉ S := by
  rw [ones,mem_union,mem_sdiff]
  have h : i ∉ S.image a.mate :=
    fun p => Finset.disjoint_left.mp a.disj m (image_mono _ v p)
  simp [m,h]

theorem left_end (a : Arcs T) (v : S ⊆ T) (m : i ∈ T) :
    a.mate i ∈ a.ones S ↔ i ∈ S := by
  rw [ones,mem_union,mem_sdiff]
  have t := a.outside _ m
  simp only [t,false_and,false_or,mem_image]
  constructor
  · rintro ⟨j,u,e⟩
    exact (a.inj (v u) m e) ▸ u
  exact fun e => ⟨_,e,rfl⟩

theorem height_lt (a : Arcs T) (v : S ⊆ T) (h : S ≠ T) :
    height a.opens < height (a.ones S) := by
  have x : (T \ S).Nonempty := sdiff_nonempty.mpr fun e => h (Subset.antisymm v e)
  have b := sum_lt_sum_of_nonempty (f:=a.mate) (g:=fun i => i) x
    (fun _ p => a.left _ (sdiff_subset p))
  unfold height
  rw [opens,ones,sum_union (a.disjoint_choice v),sum_image a.inj,
    sum_image (a.inj.mono v),←sum_sdiff (f:=a.mate) v]
  exact Nat.add_lt_add_right b _

theorem minimum (a : Arcs T) : a.ones T = a.opens := by simp [opens,ones]

end Arcs

abbrev Choice (u : FreeTags n) := ↥u.val.powerset

def word (u : FreeTags n) (s : Choice u) : Mid n :=
  ⟨(arcs u).ones s.val,mem_powersetCard.mpr
    ⟨(arcs u).selection_sub (top_iff.mp u.property).1 (mem_powerset.mp s.property),
      ((arcs u).selection_size (mem_powerset.mp s.property)).trans (top_iff.mp u.property).2.2⟩⟩

def index (S : Mid n) : Labels n := .inr (.inl S)

def oppositeSet (S : Mid n) : Mid n :=
  ⟨lights n \ S.val,mem_powersetCard.mpr ⟨sdiff_subset,mid_inv S⟩⟩

theorem invert (S : Mid n) : oppositeSet (oppositeSet S) = S :=
  Subtype.ext (Finset.sdiff_sdiff_eq_self (mi S).1)

theorem height_complement (S : Mid n) :
    height (oppositeSet S).val + height S.val = height (lights n) := sum_sdiff (mi S).1

def endpoint (u : FreeTags n) : Mid n :=
  ⟨u.val,mem_powersetCard.mpr ⟨(top_iff.mp u.property).1,(top_iff.mp u.property).2.2⟩⟩

def last (u : FreeTags n) : Choice u := ⟨u.val,mem_powerset.mpr Subset.rfl⟩

theorem leading (u : FreeTags n) :
    oppositeSet (word u (last u)) = endpoint u := by
  apply Subtype.ext
  change lights n \ (arcs u).ones u.val = u.val
  rw [(arcs u).minimum,←complete u,union_sdiff_cancel_right (arcs u).disj]

theorem lower (u : FreeTags n) (s : Choice u) (v : s ≠ last u) :
    height (oppositeSet (word u s)).val < height u.val := by
  have h : height (word u (last u)).val < height (word u s).val := by
    change height ((arcs u).ones u.val) < _
    rw [(arcs u).minimum]
    exact (arcs u).height_lt (mem_powerset.mp s.property) (fun e => v (Subtype.ext e))
  have b := height_complement (word u (last u))
  rw [leading] at b
  change height u.val + _ = _ at b
  have := height_complement (word u s)
  omega

end SmithLayers.Matching
