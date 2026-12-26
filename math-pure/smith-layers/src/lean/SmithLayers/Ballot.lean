module

public import SmithLayers.Closing

@[expose] public section

noncomputable section
namespace SmithLayers.Matching

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor SmithLayers.Weighted Finset
variable {n r i j : ℕ} {S T : Mask}

theorem top_iff : T ∈ topTags (n+1) ↔ T ⊆ lights n ∧ good T ∧ T.card = n+1 := by
  rw [topTags,mem_sdiff,is_tag,is_tag,Nat.add_sub_cancel]
  constructor
  · rintro ⟨⟨a,b,c⟩,u⟩
    exact ⟨a,b,le_antisymm c (Nat.succ_le_of_lt (lt_of_not_ge fun h => u ⟨a,b,h⟩))⟩
  rintro ⟨a,b,c⟩
  exact ⟨⟨a,b,c.le⟩,fun h => by have := h.2.2; omega⟩

def arcs (u : FreeTags n) : Arcs u.val :=
  (Arcs.construct (top_iff.mp u.property).2.1).choose

theorem complete (u : FreeTags n) : u.val ∪ (arcs u).opens = lights n :=
  (arcs u).complete (top_iff.mp u.property).1 (top_iff.mp u.property).2.2

theorem no_crossing (u : FreeTags n) : (arcs u).Noncrossing :=
  Arcs.latest_free _ (Arcs.construct (top_iff.mp u.property).2.1).choose_spec

/-- The union equation states that every light position is paired. -/
def Perfect (n : ℕ) :=
  Σ T : Mask, {a : Arcs T // T ∪ a.opens = lights n ∧ a.Noncrossing}

theorem as_tag (a : Arcs T) (p : T ∪ a.opens = lights n) : T ∈ topTags (n+1) := by
  refine top_iff.mpr ⟨?_,a.ballot,?_⟩
  · exact fun x h => p ▸ mem_union_left _ h
  have d := a.together Subset.rfl
  change (T ∪ a.opens).card = _ at d
  rw [p,lights,card_range] at d
  omega

def endpoints (n : ℕ) : FreeTags n ≃ Perfect n where
  toFun u := ⟨u.val,arcs u,complete u,no_crossing u⟩
  invFun v := ⟨v.1,as_tag v.2.val v.2.property.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨T,a,p,h⟩
    let u : FreeTags n := ⟨T,as_tag a p⟩
    have e : arcs u = a :=
      Arcs.latest_eq (Arcs.forced _ (no_crossing u) (complete u)) (Arcs.forced _ h p)
    change (⟨T,arcs u,complete u,no_crossing u⟩ : Perfect n) = _
    exact congrArg (Sigma.mk T) (Subtype.ext e)

theorem catalan (n : ℕ) :
    Nat.card (Perfect n) = (2*(n+1)).choose (n+1) - (2*(n+1)).choose n ∧
    Nat.card (Perfect n) * (n+2) = (2*(n+1)).choose (n+1) := by
  rw [← Nat.card_congr (endpoints n),Nat.card_eq_fintype_card,free_size]
  refine ⟨rfl,?_⟩
  have z := Nat.choose_succ_right_eq (2*(n+1)) n
  rw [show 2*(n+1)-n=n+2 by omega] at z
  rw [Nat.sub_mul,←z,show n+2=n+1+1 from rfl, Nat.mul_succ]
  omega

end SmithLayers.Matching
