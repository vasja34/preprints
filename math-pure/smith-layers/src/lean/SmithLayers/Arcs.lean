module

public import SmithLayers.Ambient

@[expose] public section

noncomputable section
namespace SmithLayers.Matching

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor SmithLayers.Weighted Finset
variable {n r i j : ℕ} {S T : Mask}

/-- Each marked position is a right endpoint. The default off the marked
    set only makes equality of presentations literal. -/
@[ext] structure Arcs (T : Mask) where
  mate : ℕ → ℕ
  left : ∀ i ∈ T, mate i < i
  outside : ∀ i ∈ T, mate i ∉ T
  inj : Set.InjOn mate T
  off : ∀ i ∉ T, mate i = 0

namespace Arcs

def opens (a : Arcs T) := T.image a.mate

def Latest (a : Arcs T) : Prop :=
  ∀ j ∈ T, ∀ i ∉ T, a.mate j < i → i < j → ∃ k ∈ T, k < j ∧ a.mate k = i

def Noncrossing (a : Arcs T) : Prop :=
  ∀ j ∈ T, ∀ k ∈ T, j < k → ¬ (a.mate j < a.mate k ∧ a.mate k < j)

theorem disj (a : Arcs T) : Disjoint T a.opens := by
  apply Finset.disjoint_left.mpr
  intro i h m
  obtain ⟨j,g,rfl⟩ := mem_image.mp m
  exact a.outside j g h

theorem together (a : Arcs T) (v : S ⊆ T) :
    (S ∪ S.image a.mate).card = 2*S.card := by
  have e := a.disj.mono (show S ⊆ T from v) (show S.image a.mate ⊆ a.opens from image_mono _ v)
  rw [card_union_of_disjoint e,card_image_of_injOn (a.inj.mono v),two_mul]

theorem prefix_sub (a : Arcs T) (v : S ⊆ T) (s : S ⊆ range i) :
    S ∪ S.image a.mate ⊆ range i := by
  refine union_subset s ?_
  intro k h
  obtain ⟨j,g,rfl⟩ := mem_image.mp h
  exact mem_range.mpr ((a.left j (v g)).trans (mem_range.mp (s g)))

theorem ballot (a : Arcs T) : good T := by
  intro S v i s
  have := card_le_card (a.prefix_sub v s)
  rwa [a.together v,card_range] at this

theorem complete (a : Arcs T) (v : T ⊆ range (2*r)) (h : T.card = r) :
    T ∪ a.opens = range (2*r) := by
  apply eq_of_subset_of_card_le (a.prefix_sub Subset.rfl v)
  rw [card_range,a.together Subset.rfl,h]

theorem latest_free (a : Arcs T) (h : a.Latest) : a.Noncrossing := by
  rintro j v k u l ⟨s,t⟩
  obtain ⟨b,m,g,e⟩ := h j v (a.mate k) (a.outside k u) s t
  exact (ne_of_lt (g.trans l)) (a.inj m u e)

theorem forced (a : Arcs T) (h : a.Noncrossing) (p : T ∪ a.opens = range i) :
    a.Latest := by
  intro j v k u s t
  have m : k ∈ T ∪ a.opens := by
    have j' : j ∈ T ∪ a.opens := mem_union_left _ v
    rw [p,mem_range] at j' ⊢
    exact t.trans j'
  obtain ⟨b,w,rfl⟩ := mem_image.mp ((mem_union.mp m).resolve_left u)
  refine ⟨b,w,?_,rfl⟩
  rcases lt_trichotomy b j with l|rfl|l
  · exact l
  · exact (lt_irrefl _ s).elim
  exact (h j v b w l ⟨s,t⟩).elim

theorem latest_eq {a b : Arcs T} (u : a.Latest) (v : b.Latest) : a = b := by
  apply Arcs.ext
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases m : i ∈ T
    · have l {a b : Arcs T} (s : a.Latest) (e : ∀ j < i, a.mate j = b.mate j) :
          b.mate i ≤ a.mate i := by
        by_contra! t
        obtain ⟨k,f,w,z⟩ := s i m _ (b.outside i m) t (b.left _ m)
        rw [e k w] at z
        exact w.ne (b.inj f m z)
      exact le_antisymm (l v (fun j t => (ih j t).symm)) (l u ih)
    rw [a.off i m,b.off i m]

end Arcs

end SmithLayers.Matching
