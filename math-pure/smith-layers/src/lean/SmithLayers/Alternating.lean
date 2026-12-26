module

public import SmithLayers.Selections

@[expose] public section

noncomputable section
namespace SmithLayers.Matching

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor SmithLayers.Weighted Finset
variable {n r i j : ℕ} {S T : Mask}

/-- Coordinate of ∏ (e₀ ⊗ e₁ - e₁ ⊗ e₀), with ambient indices in order. -/
def alt (u : FreeTags n) (I : Mask) : ℤ :=
  ∏ i ∈ u.val, ((if i ∈ I then 1 else 0) - (if (arcs u).mate i ∈ I then 1 else 0))

def sign (u : FreeTags n) (s : Choice u) := (-1 : ℤ) ^ s.val.card

theorem alt_zeta (u : FreeTags n) (I : Mask) :
    alt u I = ∑ s : Choice u, if (word u s).val ⊆ I then sign u s else 0 := by
  let b : Mask → ℤ := fun S => if (arcs u).ones S ⊆ I then (-1:ℤ)^S.card else 0
  change alt u I = ∑ s : Choice u, b s.val
  rw [sum_coe_sort,alt,prod_sub]
  refine sum_congr rfl fun s _ => ?_
  have g : (arcs u).ones s ⊆ I ↔
      (∀ i ∈ u.val \ s, i ∈ I) ∧ ∀ i ∈ s, (arcs u).mate i ∈ I := by
    rw [Arcs.ones,union_subset_iff,image_subset_iff]
    exact and_congr ⟨fun h i m => h m,fun h _ m => h _ m⟩ Iff.rfl
  unfold b
  simp only [prod_boole,g]
  split_ifs <;> simp_all

theorem alt_support (u : FreeTags n) {I : Mask} (r : I ⊆ lights n)
    (h : alt u I ≠ 0) : ∃ s : Choice u, (word u s).val = I := by
  let a := arcs u
  have split (i : ℕ) (m : i ∈ u.val) : i ∈ I ↔ a.mate i ∉ I := by
    have v := prod_ne_zero_iff.mp h i m
    change ((if i ∈ I then 1 else 0) - (if a.mate i ∈ I then 1 else 0) : ℤ) ≠ 0 at v
    by_cases b : i ∈ I <;> by_cases c : a.mate i ∈ I <;> simp_all
  let S := u.val.filter (fun i => a.mate i ∈ I)
  have s : S ⊆ u.val := filter_subset _ _
  refine ⟨⟨S,mem_powerset.mpr s⟩,?_⟩
  change a.ones S = I
  ext i
  by_cases m : i ∈ lights n
  · rw [←complete u] at m
    rcases mem_union.mp m with t|t
    · rw [a.right_end s t,split i t]
      simp [S,t]
    obtain ⟨j,q,rfl⟩ := mem_image.mp t
    rw [a.left_end s q]
    simp [S,q,a]
  exact iff_of_false (fun e => m (a.selection_sub (top_iff.mp u.property).1 s e))
    (fun e => m (r e))

theorem alt_singletons (u : FreeTags n) {I : Mask} (r : I ⊆ lights n) :
    alt u I = ∑ s : Choice u, if (word u s).val = I then sign u s else 0 := by
  by_cases z : I.card = n+1
  · rw [alt_zeta]
    refine sum_congr rfl fun s _ => ?_
    simp only [show (word u s).val ⊆ I ↔ (word u s).val = I from
      ⟨fun h => eq_of_subset_of_card_le h (by rw [z,(mi _).2]),fun h => h ▸ Subset.rfl⟩]
  have m (s : Choice u) : (word u s).val ≠ I := fun h => z (h ▸ (mi (word u s)).2)
  rw [sum_eq_zero (by intro s _;exact ite_eq_right (m s))]
  by_contra q
  obtain ⟨s,h⟩ := alt_support u r q
  exact m s h

end SmithLayers.Matching
