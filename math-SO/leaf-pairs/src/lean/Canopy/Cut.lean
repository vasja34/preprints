import Canopy.Witness

namespace Canopy
open Finset
variable {f : Profile} {r t : Reading} {s a b c d u v : Names} {k i j : ℕ}
def Diff (s : Names) (r t : Reading) : Prop :=
  ∃ x ∈ s, ∃ z ∈ s, x ≠ z ∧ r x z ≠ t x z

def Contains (f : Profile) (s : Names) (r t : Reading) : Prop :=
  ∃ i j y, Rect f s i j y ∧ ∀ x z, Edge i j y x z → r x z ≠ t x z

theorem Contains.up (h : Contains f a r t) (sub : a ⊆ s) : Contains f s r t := by
  obtain ⟨i,j,y,⟨hi,hj,n,e,sy,rest⟩,more⟩ := h
  exact ⟨i,j,y,⟨sub hi,sub hj,n,e,sy.trans sub,rest⟩,more⟩

/-- Each side is the disjoint union of two parts of equal mass. -/
def Balanced (f : Profile) (s : Names) : Prop :=
  ∃ a b, Disjoint a b ∧ s = a ∪ b ∧ mass f a = mass f b

theorem even_units (bal : Balanced f s) (low : ∀ x ∈ s, k ≤ f x) :
    2^(k+1) ∣ mass f s := by
  obtain ⟨a,b,d,rfl,eq⟩ := bal
  rw [add_mass f d, ← eq, ← Nat.mul_two, pow_succ]
  exact Nat.mul_dvd_mul_right (units fun _ hx => low _ (mem_union_left _ hx)) 2

theorem extract (d : Disjoint a b) (full : mass f (a ∪ b) = 2^k)
    (bal : Balanced f a) (hi : i ∈ a) (low : ∀ x ∈ a, f i ≤ f x)
    (small : ∃ x ∈ b, f x ≤ f i)
    (cut : ∀ x ∈ a, ∀ z ∈ b, r x z ≠ t x z ∧ r z x ≠ t z x) :
    Contains f (a ∪ b) r t := by
  have da := even_units bal low
  have big := Nat.le_of_dvd (positive (f := f) ⟨i,hi⟩) da
  rw [add_mass f d] at full
  have le : f i + 1 ≤ k :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have db : 2^(f i+1) ∣ mass f b := by
    apply (Nat.dvd_add_iff_right da).mpr
    rw [full]; exact pow_dvd_pow 2 le
  obtain ⟨j,hj,ne,e⟩ := repeat_min hi low da
  obtain ⟨y,ys,my⟩ := fill (residue db small)
    (fun _ hx => pow_dvd_pow 2 (Nat.le.step (mem_filter.mp hx).2))
  have sub := ys.trans (filter_subset ..)
  have no := disjoint_left.mp d
  refine ⟨i,j,y,⟨mem_union_left _ hi,mem_union_left _ hj,ne.symm,e.symm,
    sub.trans subset_union_right,fun h => no hi (sub h), fun h => no hj (sub h),
    fun _ h => (mem_filter.mp (ys h)).2,my⟩,?_⟩
  rintro x z (⟨rfl|rfl,h⟩|⟨rfl|rfl,h⟩)
  exacts [(cut _ hi _ (sub h)).1,(cut _ hj _ (sub h)).1,
          (cut _ hi _ (sub h)).2,(cut _ hj _ (sub h)).2]

theorem from_cut (d : Disjoint a b) (full : mass f (a ∪ b) = 2^k)
    (ba : Balanced f a) (bb : Balanced f b) (ha : a.Nonempty) (hb : b.Nonempty)
    (cut : ∀ x ∈ a, ∀ z ∈ b, r x z ≠ t x z ∧ r z x ≠ t z x) :
    Contains f (a ∪ b) r t := by
  obtain ⟨i,hi,li⟩ := exists_min_image a f ha
  obtain ⟨j,hj,lj⟩ := exists_min_image b f hb
  rcases le_total (f j) (f i) with h|h
  · exact extract d full ba hi li ⟨j,hj,h⟩ cut
  rw [union_comm] at full ⊢
  exact extract d.symm full bb hj lj ⟨i,hi,h⟩ fun x hx z hz => (cut z hz x hx).symm

theorem parts (ab : Disjoint a b) (cd : Disjoint c d) (e : a ∪ b = c ∪ d)
    (ma : mass f a = mass f b) (mc : mass f c = mass f d) :
    Balanced f (a ∩ c ∪ b ∩ d) := by
  have dp : Disjoint (a ∩ c) (b ∩ d) := ab.mono inter_subset_left inter_subset_left
  have split : ∀ p q r : Names, Disjoint q r → p ⊆ q ∪ r →
      mass f p = mass f (p ∩ q) + mass f (p ∩ r) := by
    intro p q r dis sub
    rw [← add_mass f (dis.mono (inter_subset_right (s₁ := p)) inter_subset_right)]
    congr 1
    ext x
    simp only [mem_union,mem_inter]
    exact ⟨fun h => (mem_union.mp (sub h)).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
  have u := split a c d cd (e ▸ subset_union_left)
  have v := split b c d cd (e ▸ subset_union_right)
  have w := split c a b ab (e.symm ▸ subset_union_left)
  have z := split d a b ab (e.symm ▸ subset_union_right)
  rw [inter_comm c a,inter_comm c b] at w
  rw [inter_comm d a,inter_comm d b] at z
  exact ⟨_,_,dp,rfl,by omega⟩

theorem Tree.view (h : Tree f r (k+1) s) (many : ∀ i, s ≠ {i}) :
    ∃ a b, s = a ∪ b ∧ Disjoint a b ∧ Tree f r k a ∧ Tree f r k b ∧
    ∀ x ∈ a, ∀ y ∈ b, r x y = k+1 ∧ r y x = k+1 := by
  generalize eh : k+1 = n at h
  cases h with
  | leaf i => exact (many i rfl).elim
  | node d l m c => cases eh; exact ⟨_,_,rfl,d,l,m,c⟩


theorem side_change (l : Tree f r k a) (m : Tree f r k b)
    (cd : Disjoint c d) (cr : ∀ x ∈ c, ∀ z ∈ d, t x z = k+1 ∧ t z x = k+1)
    (_hx : i ∈ a ∩ c ∪ b ∩ d) (_hz : j ∈ a ∩ d ∪ b ∩ c) :
    (i ∈ a ∩ c ∧ j ∈ a ∩ d ∨ i ∈ b ∩ d ∧ j ∈ b ∩ c) →
      r i j ≠ t i j ∧ r j i ≠ t j i := by

  simp only [mem_inter]
  rintro (⟨⟨u,v⟩,w,z⟩|⟨⟨u,v⟩,w,z⟩)
  · have ne : i ≠ j := fun e => disjoint_left.mp cd v (e.symm ▸ z)
    have := l.bound u w ne
    have := l.bound w u ne.symm
    have := cr _ v _ z
    omega
  · have ne : j ≠ i := fun e => disjoint_left.mp cd z (e.symm ▸ v)
    have := m.bound w u ne
    have := m.bound u w ne.symm
    have := cr _ z _ v
    omega

theorem descend (cr : ∀ x ∈ a, ∀ y ∈ b, r x y = k+1 ∧ r y x = k+1)
    (ct : ∀ x ∈ a, ∀ y ∈ b, t x y = k+1 ∧ t y x = k+1)
    (diff : Diff (a ∪ b) r t) : Diff a r t ∨ Diff b r t := by
  obtain ⟨x,hx,y,hy,ne,change⟩ := diff
  rcases mem_union.mp hx with u|u <;> rcases mem_union.mp hy with v|v
  · exact .inl ⟨_,u,_,v,ne,change⟩
  · exact (change ((cr x u y v).1.trans (ct x u y v).1.symm)).elim
  · exact (change ((cr y v x u).2.trans (ct y v x u).2.symm)).elim
  · exact .inr ⟨_,u,_,v,ne,change⟩

set_option maxHeartbeats 700000 in
theorem containment (hr : Tree f r k s) (ht : Tree f t k s) (diff : Diff s r t) :
    Contains f s r t := by
  induction hr with
  | leaf => simp [Diff] at diff
  | @node k a b ab l m cr il im =>
    obtain ⟨c,d,eq,cd,p,q,ct⟩ := ht.view (by
      rintro i hi
      rw [hi] at diff
      simp [Diff] at diff)
    have recurse : ∀ (u v : Names), Tree f t k u → Tree f t k v →
        (∀ x ∈ u, ∀ y ∈ v, t x y = k+1 ∧ t y x = k+1) →
        a = u → b = v → Contains f (a ∪ b) r t := by
      rintro _ _ tu tv cc rfl rfl
      exact (descend cr cc diff).elim (fun h => (il tu h).up subset_union_left)
        (fun h => (im tv h).up subset_union_right)
    have fab (x : ℕ) : x ∈ a → x ∉ b := fun hx => disjoint_left.mp ab hx
    have fcd (x : ℕ) : x ∈ c → x ∉ d := fun hx => disjoint_left.mp cd hx
    have cover (x : ℕ) : x ∈ a ∨ x ∈ b ↔ x ∈ c ∨ x ∈ d := by
      simp only [← mem_union, eq]
    by_cases same : a = c ∧ b = d
    · exact recurse c d p q ct same.1 same.2
    by_cases swap : a = d ∧ b = c
    · exact recurse d c q p (fun _ h _ g => (ct _ g _ h).symm) swap.1 swap.2
    let u := a ∩ c ∪ b ∩ d
    let v := a ∩ d ∪ b ∩ c
    have duv : Disjoint u v := by
      apply disjoint_left.mpr
      intro x
      simp only [u,v,mem_union,mem_inter]
      specialize cover x
      specialize fab x; specialize fcd x; grind only
    have euv : a ∪ b = u ∪ v := by
      ext x
      simp only [u,v,mem_union,mem_inter]
      specialize cover x
      grind only
    have hu : u.Nonempty := by
      by_contra! empty
      have none (x : ℕ) : x ∉ u := by simp [empty]
      simp only [u,mem_union,mem_inter] at none
      apply swap
      constructor <;> ext x <;> specialize cover x <;> specialize none x <;> specialize fab x <;> specialize fcd x <;> grind only
    have hv : v.Nonempty := by
      by_contra! empty
      have none (x : ℕ) : x ∉ v := by simp [empty]
      simp only [v,mem_union,mem_inter] at none
      apply same
      constructor <;> ext x <;> specialize cover x <;> specialize none x <;> specialize fab x <;> specialize fcd x <;> grind only
    have tot := ht.total
    rw [euv] at tot ⊢
    refine from_cut duv tot (parts ab cd eq (l.total.trans m.total.symm) (p.total.trans q.total.symm))
      (parts ab cd.symm (eq.trans (union_comm ..)) (l.total.trans m.total.symm)
        (q.total.trans p.total.symm)) hu hv ?_
    intro x hx z hz
    rcases mem_union.mp hx with f1|f1 <;> rcases mem_union.mp hz with f2|f2
    · exact side_change l m cd ct hx hz (.inl ⟨f1,f2⟩)
    · exact (side_change p q ab cr (by rw [inter_comm c a, inter_comm d b]; exact hx)
        (mem_union_left _ (by rw [inter_comm]; exact f2))
        (.inl ⟨by rw [inter_comm]; exact f1,by rw [inter_comm]; exact f2⟩)).imp Ne.symm Ne.symm
    · exact (side_change p q ab cr (by rw [inter_comm c a, inter_comm d b]; exact hx)
        (mem_union_right _ (by rw [inter_comm]; exact f2))
        (.inr ⟨by rw [inter_comm]; exact f1,by rw [inter_comm]; exact f2⟩)).imp Ne.symm Ne.symm
    · exact side_change l m cd ct hx hz (.inr ⟨f1,f2⟩)

end Canopy
