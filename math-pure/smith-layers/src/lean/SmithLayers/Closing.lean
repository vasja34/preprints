module

public import SmithLayers.Arcs

@[expose] public section

noncomputable section
namespace SmithLayers.Matching

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor SmithLayers.Weighted Finset
variable {n r i j : ℕ} {S T : Mask}

namespace Arcs

theorem available (a : Arcs T) (v : ∀ i ∈ T, i < j) (e : good (insert j T)) :
    (range j \ (T ∪ a.opens)).Nonempty := by
  have jn : j ∉ T := fun h => (v j h).false
  have b := e _ Subset.rfl (j+1) (by
    intro i m
    rw [mem_range]
    rcases mem_insert.mp m with rfl|h
    · omega
    exact (v i h).trans (Nat.lt_succ_self _))
  rw [card_insert_of_notMem jn] at b
  have z : (T ∪ a.opens).card < (range j).card := by
    rw [opens,a.together Subset.rfl,card_range]
    omega
  obtain ⟨i,m,h⟩ := exists_mem_notMem_of_card_lt_card z
  exact ⟨i,mem_sdiff.mpr ⟨m,h⟩⟩

def close (a : Arcs T) (v : ∀ i ∈ T, i < j) (i : ℕ)
    (x : i ∈ range j \ (T ∪ a.opens)) : Arcs (insert j T) where
  mate k := if k=j then i else a.mate k
  left k h := by
    split
    · subst k;exact mem_range.mp (mem_sdiff.mp x).1
    exact a.left _ ((mem_insert.mp h).resolve_left (by assumption))
  outside k h := by
    split
    · exact fun p => (mem_insert.mp p).elim (mem_range.mp (mem_sdiff.mp x).1).ne
        (fun m => (mem_sdiff.mp x).2 (mem_union_left _ m))
    rename_i l
    have s := (mem_insert.mp h).resolve_left l
    exact fun p => (mem_insert.mp p).elim ((a.left k s).trans (v k s)).ne (a.outside k s)
  inj := by
    have w (l) (m : l ∈ T) : a.mate l ≠ i := fun u =>
      (mem_sdiff.mp x).2 (mem_union_right _ (mem_image.mpr ⟨l,m,u⟩))
    intro k h l p e
    change (if k=j then i else a.mate k) = (if l=j then i else a.mate l) at e
    split_ifs at e with b c c
    · exact b.trans c.symm
    · exact (w l ((mem_insert.mp p).resolve_left c) e.symm).elim
    · exact (w k ((mem_insert.mp h).resolve_left b) e).elim
    exact a.inj ((mem_insert.mp h).resolve_left b) ((mem_insert.mp p).resolve_left c) e
  off k h := by
    have z := not_or.mp (h ∘ mem_insert.mpr)
    simp [z.1,a.off k z.2]

theorem close_latest (a : Arcs T) (h : a.Latest) (v : ∀ i ∈ T, i < j)
    (e : good (insert j T)) :
    ∃ b : Arcs (insert j T), b.Latest := by
  let s := range j \ (T ∪ a.opens)
  have u : s.Nonempty := a.available v e
  let i := s.max' u
  let b := a.close v i (s.max'_mem u)
  have old (l) (t : l ∈ T) : b.mate l = a.mate l := ite_eq_right (v l t).ne
  refine ⟨b,fun l t k m w g => ?_⟩
  have kn : k ∉ T := fun z => m (mem_insert_of_mem z)
  rcases mem_insert.mp t with rfl|t
  · have r : k ∈ T ∪ a.opens := by
      by_contra d
      have p : k ∈ s := mem_sdiff.mpr ⟨mem_range.mpr g,d⟩
      have f : b.mate l = i := ite_eq_left rfl
      rw [f] at w
      exact w.not_ge (le_max' _ _ p)
    obtain ⟨q,y,z⟩ := mem_image.mp ((mem_union.mp r).resolve_left kn)
    exact ⟨q,mem_insert_of_mem y,v _ y,(old q y).trans z⟩
  rw [old l t] at w
  obtain ⟨q,y,p,z⟩ := h _ t _ kn w g
  exact ⟨q,mem_insert_of_mem y,p,(old q y).trans z⟩

theorem construct (t : good T) : ∃ a : Arcs T, a.Latest := by
  induction T using Finset.induction_on_max with
  | empty => exact ⟨⟨fun _ => 0,by simp,by simp,by simp,by simp⟩,by simp [Latest]⟩
  | insert j T v ih =>
    obtain ⟨a,h⟩ := ih (hereditary t (subset_insert _ _))
    exact close_latest a h v t

end Arcs

end SmithLayers.Matching
