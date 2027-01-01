import Canopy.Core

namespace Canopy
open Finset
variable {f : Profile} {s a b : Names} {r t : Reading} {k i j : ℕ}

theorem Tree.symmetry (h : Tree f r k s) (hi : i ∈ s) (hj : j ∈ s) : r i j = r j i := by
  induction h with
  | leaf => simp_all
  | node d _ _ c l m =>
    rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
    · exact l u v
    · exact (c _ u _ v).1.trans (c _ u _ v).2.symm
    · exact (c _ v _ u).2.trans (c _ v _ u).1.symm
    · exact m u v

/-- Recover the unordered split by testing which leaves share a child. -/
theorem child_block (l : Tree f r k a) (m : Tree f r k b)
    (cross : ∀ x ∈ a, ∀ y ∈ b, r x y = k+1 ∧ r y x = k+1)
    (hi : i ∈ a ∪ b) (hj : j ∈ a ∪ b) (ne : i ≠ j) :
    r i j ≤ k ↔ (i ∈ a ∧ j ∈ a) ∨ (i ∈ b ∧ j ∈ b) := by
  constructor
  · intro le
    rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
    · exact .inl ⟨u,v⟩
    · have := (cross _ u _ v).1; omega
    · have := (cross _ v _ u).2; omega
    · exact .inr ⟨u,v⟩
  · rintro (⟨u,v⟩|⟨u,v⟩)
    exacts [l.bound u v ne,m.bound u v ne]

theorem Tree.depth (h : Tree f r k s) (hi : i ∈ s) : f i ≤ k :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((atom_le hi).trans h.total.le)

theorem Tree.span (h : Tree f r k s) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    f i < r i j ∧ f j < r i j := by
  induction h with
  | leaf => simp_all
  | node d ha hb c l m =>
    rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
    · exact l u v
    · rw [(c _ u _ v).1]; exact ⟨Nat.lt_succ_of_le (ha.depth u),Nat.lt_succ_of_le (hb.depth v)⟩
    · rw [(c _ v _ u).2]; exact ⟨Nat.lt_succ_of_le (hb.depth u),Nat.lt_succ_of_le (ha.depth v)⟩
    · exact m u v

def gap (x y : ℕ) := x - y + (y - x)
def path (f : Profile) (r : Reading) (i j : ℕ) := r i j - f i + (r i j - f j)

theorem units_bridge (h : Tree f r k s) (g : Tree f t k s)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    (path f r i j = path f t i j ↔ r i j = t i j) ∧
    gap (path f r i j) (path f t i j) = 2 * gap (r i j) (t i j) ∧
    gap (k-r i j) (k-t i j) = gap (r i j) (t i j) := by
  have := h.span hi hj ne
  have := g.span hi hj ne
  have := h.bound hi hj ne
  have := g.bound hi hj ne
  unfold gap path
  omega

def scan (f : Profile) (s : Names) (q : ℕ → ℕ → Bool) : Bool :=
  decide (∀ x ∈ s, ∀ z ∈ s, x = z ∨ f x ≠ f z ∨ mass f (s.filter fun u =>
      u ≠ x ∧ u ≠ z ∧ f u ≤ f x ∧ q x u = false ∧ q z u = false) < 2^(f x+1))

theorem scan_correct (q : ℕ → ℕ → Bool) (full : mass f s = 2^k)
    (sym : ∀ x z, q x z = q z x) :
    scan f s q = true ↔ Separates f s k (fun x z => q x z = true) := by
  rw [separating_iff full (fun x z h => (sym x z).symm.trans h)]
  have eq (i j : ℕ) : (s.filter fun u =>
      u ≠ i ∧ u ≠ j ∧ f u ≤ f i ∧ q i u = false ∧ q j u = false) =
        pool f s (fun x z => q x z = true) i j := by
    ext u
    simp [mem_pool]
  simp only [scan,decide_eq_true_eq,eq]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  grind only

end Canopy
#print axioms Canopy.containment
#print axioms Canopy.attain
#print axioms Canopy.separating_iff
#print axioms Canopy.minimal
#print axioms Canopy.scan_correct

namespace Canopy
variable {f : Profile} {s : Names} {n : ℕ} {r t : Reading}

/-- Inclusion concerns only distinct names in this profile. -/
def Inside (s : Names) (r t u v : Reading) : Prop :=
  ∀ x ∈ s, ∀ z ∈ s, x ≠ z → r x z ≠ t x z → u x z ≠ v x z

def Minimal (f : Profile) (s : Names) (n : ℕ) (r t : Reading) : Prop :=
  Diff s r t ∧ ∀ u v, Tree f u n s → Tree f v n s → Diff s u v →
    Inside s u v r t → Inside s r t u v

theorem Rect.domain {i j x z : ℕ} {y : Names} (h : Rect f s i j y)
    (e : Edge i j y x z) : x ∈ s ∧ z ∈ s ∧ x ≠ z := by
  obtain ⟨a,b,_,_,sub,ni,nj,_⟩ := h
  rcases e with ⟨rfl|rfl,p⟩|⟨rfl|rfl,p⟩
  · exact ⟨a,sub p,fun h => ni (h.symm ▸ p)⟩
  · exact ⟨b,sub p,fun h => nj (h.symm ▸ p)⟩
  · exact ⟨sub p,a,fun h => ni (h ▸ p)⟩
  · exact ⟨sub p,b,fun h => nj (h ▸ p)⟩

theorem minimal_iff (hr : Tree f r n s) (ht : Tree f t n s) :
    Minimal f s n r t ↔ ∃ i j y, Rect f s i j y ∧
      ∀ x ∈ s, ∀ z ∈ s, x ≠ z → (r x z ≠ t x z ↔ Edge i j y x z) := by
  constructor
  · rintro ⟨diff,least⟩
    obtain ⟨i,j,y,h,sub⟩ := containment hr ht diff
    obtain ⟨u,v,hu,hv,e⟩ := attain hr.total h
    have inc : Inside s u v r t := fun x hx z hz _ d =>
      sub x z (Classical.byContradiction fun no => d ((e x hx z hz).2 no))
    have back := least u v hu hv (h.diff e) inc
    refine ⟨i,j,y,h,fun x hx z hz ne => ⟨fun d => ?_,sub x z⟩⟩
    by_contra no
    exact back x hx z hz ne d ((e x hx z hz).2 no)
  · rintro ⟨i,j,y,h,iff'⟩
    constructor
    · obtain ⟨x,hx,_⟩ := h.two
      have e : Edge i j y i x := .inl ⟨.inl rfl,hx⟩
      obtain ⟨a,b,ne⟩ := h.domain e
      exact ⟨_,a,_,b,ne,(iff' _ a _ b ne).mpr e⟩
    intro u v hu hv diff inc
    obtain ⟨p,q,b,g,sub⟩ := containment hu hv diff
    have back := minimal h g (fun x z e => by
      obtain ⟨a,c,ne⟩ := g.domain e
      exact (iff' _ a _ c ne).mp (inc _ a _ c ne (sub _ _ e)))
    exact fun x hx z hz ne d => sub x z (back x z ((iff' x hx z hz ne).mp d))

end Canopy
#print axioms Canopy.minimal_iff
