import Canopy.Dyadic

namespace Canopy
open Finset

/-- The root has reverse level k. Readings off the cluster and on its diagonal are free. -/
inductive Tree (f : Profile) (r : Reading) : ℕ → Names → Prop
  | leaf (i) : Tree f r (f i) {i}
  | node {k a b} (dis : Disjoint a b) (left : Tree f r k a) (right : Tree f r k b)
      (cross : ∀ x ∈ a, ∀ y ∈ b, r x y = k+1 ∧ r y x = k+1) :
      Tree f r (k+1) (a ∪ b)

variable {f : Profile} {r t : Reading} {s a b : Names} {k n i j : ℕ}

theorem Tree.total (h : Tree f r k s) : mass f s = 2^k := by
  induction h with
  | leaf => simp [mass]
  | node d _ _ _ l m => rw [add_mass f d, l, m, twice]

theorem Tree.inhabited (h : Tree f r k s) : s.Nonempty :=
  nonempty (by rw [h.total]; exact Nat.two_pow_pos _)

theorem Tree.bound (h : Tree f r k s) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    r i j ≤ k := by
  induction h with
  | leaf => simp_all
  | node d _ _ c l m =>
    rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
    · exact Nat.le.step (l u v)
    · exact (c _ u _ v).1.le
    · exact (c _ v _ u).2.le
    · exact Nat.le.step (m u v)

theorem Tree.copy (h : Tree f r k s)
    (eq : ∀ x ∈ s, ∀ y ∈ s, t x y = r x y) : Tree f t k s := by
  induction h with
  | leaf => constructor
  | node d _ _ c l m =>
    refine .node d (l fun x hx y hy => eq x (mem_union_left _ hx) y (mem_union_left _ hy))
      (m fun x hx y hy => eq x (mem_union_right _ hx) y (mem_union_right _ hy)) ?_
    intro x hx y hy
    rw [eq x (mem_union_left _ hx) y (mem_union_right _ hy),
        eq y (mem_union_right _ hy) x (mem_union_left _ hx)]
    exact c x hx y hy

def join (k : ℕ) (a : Names) (r t : Reading) : Reading := fun i j =>
  if i ∈ a then (if j ∈ a then r i j else k+1) else (if j ∈ a then k+1 else t i j)

theorem join_tree (d : Disjoint a b) (l : Tree f r k a) (m : Tree f t k b) :
    Tree f (join k a r t) (k+1) (a ∪ b) := by
  have no := disjoint_left.mp d.symm
  exact .node d (l.copy fun _ h _ g => by simp [join,h,g])
    (m.copy fun _ h _ g => by simp [join,no h,no g])
    (fun _ h _ g => by simp [join,h,no g])

theorem split_mass (h : mass f s = 2^(k+1)) (bd : ∀ i ∈ s, f i ≤ k) :
    ∃ a b, Disjoint a b ∧ a ∪ b = s ∧ mass f a = 2^k ∧ mass f b = 2^k := by
  rw [twice] at h
  obtain ⟨a,ha,e⟩ := fill (show 2^k ≤ mass f s by omega)
    (fun i hi => pow_dvd_pow 2 (bd i hi))
  have := tail_mass f ha
  exact ⟨a,s \ a,disjoint_sdiff,union_sdiff_of_subset ha,e,by omega⟩

theorem strict_atom (h : mass f s = 2^k) (hi : i ∈ s) (ne : s ≠ {i}) : f i < k := by
  have hp : (s.erase i).Nonempty := by
    by_contra! e
    exact ne (by rw [← insert_erase hi, e]; rfl)
  have hp' := positive (f := f) hp
  have he : mass f (s.erase i) + 2^f i = mass f s :=
    sum_erase_add s (fun x => (2:ℕ)^f x) hi
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)

/-- Kraft realization at an arbitrary scale. -/
theorem realize (h : mass f s = 2^k) : ∃ r, Tree f r k s := by
  induction k generalizing s with
  | zero =>
    by_cases one : ∃ i, s = {i}
    · obtain ⟨i,rfl⟩ := one
      have e := (Nat.pow_right_injective (by decide : 1 < 2)) (show 2 ^ f i = 2 ^ 0 by simpa [mass] using h)
      rw [← e]
      exact ⟨fun _ _ => 0,.leaf i⟩
    push Not at one
    obtain ⟨i,hi⟩ := nonempty (show 0 < mass f s by rw [h]; exact Nat.two_pow_pos _)
    have := strict_atom h hi (one i)
    omega
  | succ k ih =>
    by_cases one : ∃ i, s = {i}
    · obtain ⟨i,rfl⟩ := one
      simp [mass] at h
      exact ⟨fun _ _ => 0, h ▸ Tree.leaf i⟩
    push Not at one
    obtain ⟨a,b,d,rfl,ha,hb⟩ := split_mass h (fun i hi => Nat.le_of_lt_succ (strict_atom h hi (one i)))
    obtain ⟨r,l⟩ := ih ha
    obtain ⟨t,m⟩ := ih hb
    exact ⟨_,join_tree d l m⟩

end Canopy
