module

public import SmithLayers.Moments
public import SmithLayers.Diagonal

@[expose] public section
namespace SmithLayers
open Finset
variable {G : Type*} [AddCommGroup G] {r d : ℕ} {T : Mask}

theorem count_extensions (U : Mask) (c : T.card ≤ d) (u : U ⊆ range r)
    (v : G) :
    (∑ Y ∈ layer r d, if T ⊆ Y then (if Y ⊆ U then v else 0) else 0) =
    (U.card-T.card).choose (d-T.card) • (if T ⊆ U then v else 0) := by
  by_cases t : T ⊆ U
  · rw [ite_eq_left t, ← card_filter_powersetCard_subset T U d t c, ← sum_const, sum_filter]
    symm
    trans ∑ Y ∈ U.powersetCard d, if T ⊆ Y then (if Y ⊆ U then v else 0) else 0
    · apply sum_congr rfl
      intro Y h
      simp [(mem_powersetCard.mp h).1]
    exact sum_subset (fun Y h => mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp h).1.trans u,(mem_powersetCard.mp h).2⟩) (by
        intro Y h k
        have a : ¬Y ⊆ U := fun j => k (mem_powersetCard.mpr ⟨j,(mem_powersetCard.mp h).2⟩)
        simp [a])
  · rw [ite_eq_right t,smul_zero]
    apply sum_eq_zero
    intro Y _
    split_ifs with h k
    · exact (t (h.trans k)).elim
    all_goals rfl

def ordinary (r : ℕ) (X : Mask → G) (f : ℕ → G) (Y : Mask) :=
  moment (2*r) r X Y + f Y.card

def weighted (r d : ℕ) (M : Mask → G) (f : ℕ → G) (T : Mask) :=
  (r-T.card).choose (d-T.card) • M T + (2*r-T.card).choose (d-T.card) • f d

theorem transform (X : Mask → G) (f : ℕ → G) (t : T ∈ tags (2*r) d) :
    moment (2*r) d (ordinary r X f) T =
      weighted r d (moment (2*r) r X) f T := by
  obtain ⟨u,_,c⟩ := is_tag.mp t
  unfold weighted ordinary moment
  simp only [ite_add_zero, ite_sum_zero, sum_add_distrib]
  congr 1
  · rw [sum_comm, Finset.smul_sum]
    apply sum_congr rfl
    intro U h
    obtain ⟨s,k⟩ := mem_powersetCard.mp h
    simpa only [k] using count_extensions U c s (X U)
  · rw [← sum_filter]
    trans ∑ _Y ∈ (layer (2*r) d).filter (T ⊆ ·), f d
    · apply sum_congr rfl
      intro Y h
      rw [(mem_powersetCard.mp (mem_filter.mp h).1).2]
    · rw [sum_const,card_filter_powersetCard_subset _ _ _ u c,card_range]

theorem cut_equations (X : Mask → G) (f : ℕ → G) (b : d ≤ r) :
    (∀ Y ∈ layer (2*r) d, ordinary r X f Y = 0) ↔
    ∀ T ∈ tags (2*r) d, weighted r d (moment (2*r) r X) f T = 0 := by
  constructor
  · intro h T t
    rw [← transform X f t]
    exact sum_eq_zero (fun Y u => by simp [h Y u])
  · intro h
    apply separate (by omega)
    intro T t
    exact (transform X f t).trans (h T t)

end SmithLayers
