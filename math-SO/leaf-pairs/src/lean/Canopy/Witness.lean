import Canopy.Trees

namespace Canopy
open Finset

def Rect (f : Profile) (s : Names) (i j : ℕ) (y : Names) : Prop :=
  i ∈ s ∧ j ∈ s ∧ i ≠ j ∧ f i = f j ∧ y ⊆ s ∧ i ∉ y ∧ j ∉ y ∧
  (∀ x ∈ y, f x ≤ f i) ∧ mass f y = 2^(f i+1)

def Edge (i j : ℕ) (y : Names) (x z : ℕ) : Prop :=
  ((x = i ∨ x = j) ∧ z ∈ y) ∨ ((z = i ∨ z = j) ∧ x ∈ y)

def Exact (i j : ℕ) (y : Names) (s : Names) (r t : Reading) : Prop :=
  ∀ x ∈ s, ∀ z ∈ s, (Edge i j y x z → (r x z = t x z + 1 ∨ t x z = r x z + 1)) ∧
    (¬ Edge i j y x z → r x z = t x z)

variable {f : Profile} {r t : Reading} {s a b y : Names} {k n i j : ℕ}

/-- Choose a sibling of the required mass without breaking any other leaf. -/
theorem sibling (full : mass f s = 2^n) (sub : a ⊆ s)
    (ha : mass f a = 2^k) (lt : k < n) :
    ∃ b ⊆ s \ a, mass f b = 2^k := by
  let u := (s \ a).filter fun i => f i ≤ k
  have hd : 2^(k+1) ∣ mass f ((s \ a).filter fun i => ¬ f i ≤ k) :=
    units fun _ hx => Nat.lt_of_not_ge (mem_filter.mp hx).2
  have hn : 2^(k+1) ∣ mass f s := full.symm ▸ pow_dvd_pow 2 lt
  have e : mass f u + mass f ((s \ a).filter fun i => ¬ f i ≤ k) = mass f (s \ a) :=
    sum_filter_add_sum_filter_not .. 
  have : 2^(k+1) ∣ mass f u + 2^k := by
    apply (Nat.dvd_add_iff_left hd).mpr
    have := tail_mass f sub
    convert hn using 1
    omega
  have bound := Nat.le_of_dvd (show 0 < mass f u + 2^k by have := Nat.two_pow_pos k; omega) this
  rw [twice] at bound
  obtain ⟨b,hb,eb⟩ := fill (show 2^k ≤ mass f u by omega)
    (fun _ hx => pow_dvd_pow 2 (mem_filter.mp hx).2)
  exact ⟨b,hb.trans (filter_subset ..),eb⟩

theorem enlarge (full : mass f s = 2^n) (sub : a ⊆ s)
    (hi : i ∈ a) (hj : j ∈ a) (hy : y ⊆ a)
    (hr : Tree f r k a) (ht : Tree f t k a) (ex : Exact i j y a r t) :
    ∃ r t, Tree f r n s ∧ Tree f t n s ∧ Exact i j y s r t := by
  have le : k ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← full, ← hr.total]
    exact sum_le_sum_of_subset sub
  induction le using Nat.decreasingInduction generalizing a r t with
  | self =>
    have h : s \ a = ∅ := by
      by_contra ne
      have := positive (f := f) (ne_empty_iff_nonempty.mp ne)
      have := tail_mass f sub
      have := hr.total
      omega
    have e := union_sdiff_of_subset sub
    rw [h,union_empty] at e
    exact ⟨r,t,e ▸ hr,e ▸ ht,e ▸ ex⟩
  | of_succ k lt ih =>
    obtain ⟨b,hb,eb⟩ := sibling full sub hr.total lt
    obtain ⟨w,hw⟩ := realize eb
    have d : Disjoint a b := disjoint_left.mpr fun _ hx hz => (mem_sdiff.mp (hb hz)).2 hx
    refine ih (union_subset sub (hb.trans sdiff_subset)) (mem_union_left _ hi)
      (mem_union_left _ hj) (hy.trans subset_union_left) (join_tree d hr hw) (join_tree d ht hw) ?_
    intro x _ z _
    have inside : Edge i j y x z → x ∈ a ∧ z ∈ a := by
      rintro (⟨rfl|rfl,h⟩|⟨rfl|rfl,h⟩)
      exacts [⟨hi,hy h⟩,⟨hj,hy h⟩,⟨hy h,hi⟩,⟨hy h,hj⟩]
    by_cases hx : x ∈ a <;> by_cases hz : z ∈ a
    · simpa [join,hx,hz] using ex x hx z hz
    all_goals
      have e : ¬ Edge i j y x z := fun h => by have := inside h; tauto
      simp [e,join,hx,hz]

def fork (k i j : ℕ) (b : Names) (r t : Reading) :=
  join (k+1) (insert i b) (join k {i} (fun _ _ => 0) r) (join k {j} (fun _ _ => 0) t)

theorem fork_tree (same : f i = f j) (ne : i ≠ j) (hi : i ∉ a ∪ b) (hj : j ∉ a ∪ b)
    (d : Disjoint a b) (ha : Tree f r (f i) a) (hb : Tree f t (f i) b) :
    Tree f (fork (f i) i j a r t) (f i+2) (insert i (insert j (a ∪ b))) := by
  simp only [mem_union,not_or] at hi hj
  have l := join_tree (r := fun _ _ => 0) (disjoint_singleton_left.mpr hi.1) (.leaf i) ha
  have jleaf : Tree f (fun _ _ => 0) (f i) {j} := same.symm ▸ Tree.leaf j
  have m := join_tree (disjoint_singleton_left.mpr hj.2) jleaf hb
  have h : Disjoint ({i} ∪ a) ({j} ∪ b) := by simp [Ne.symm ne,hi,hj,d]
  simpa [fork,insert_comm j i] using join_tree h l m

theorem switch (k : ℕ) (ne : i ≠ j) (hi : i ∉ a ∪ b) (hj : j ∉ a ∪ b)
    (d : Disjoint a b) (r t : Reading) :
    Exact i j (a ∪ b) (insert i (insert j (a ∪ b))) (fork k i j a r t) (fork k i j b t r) := by
  simp only [mem_union,not_or] at hi hj
  intro x hx z hz
  simp only [mem_insert,mem_union] at hx hz
  have l := disjoint_left.mp d
  have m := disjoint_left.mp d.symm
  have ai : ∀ z ∈ a, z ≠ i := fun z h e => hi.1 (e ▸ h)
  have aj : ∀ z ∈ a, z ≠ j := fun z h e => hj.1 (e ▸ h)
  have bi : ∀ z ∈ b, z ≠ i := fun z h e => hi.2 (e ▸ h)
  have bj : ∀ z ∈ b, z ≠ j := fun z h e => hj.2 (e ▸ h)
  rcases hx with rfl|rfl|hx|hx <;> rcases hz with rfl|rfl|hz|hz <;>
    simp [Edge, fork, join, *, Ne.symm ne]

theorem attain (full : mass f s = 2^n) (h : Rect f s i j y) :
    ∃ r t, Tree f r n s ∧ Tree f t n s ∧ Exact i j y s r t := by
  obtain ⟨u,v,ne,same,sub,hi,hj,bd,tot⟩ := h
  obtain ⟨a,b,d,rfl,ha,hb⟩ := split_mass tot bd
  obtain ⟨r,hr⟩ := realize ha
  obtain ⟨t,ht⟩ := realize hb
  have p := fork_tree same ne hi hj d hr ht
  rw [union_comm] at hi hj
  have q := fork_tree same ne hi hj d.symm ht hr
  rw [union_comm] at q hi hj
  exact enlarge full (insert_subset u (insert_subset v sub)) (by simp) (by simp)
    (subset_insert .. |>.trans (subset_insert ..)) p q (switch _ ne hi hj d r t)

end Canopy
