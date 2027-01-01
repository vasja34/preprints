import Canopy.Cut

namespace Canopy
open Finset
variable {f : Profile} {r t : Reading} {s a b y : Names} {k n i j : ℕ}

theorem Rect.diff (h : Rect f s i j y) (e : Exact i j y s r t) : Diff s r t := by
  obtain ⟨u,_,_,_,sub,hi,_,_,m⟩ := h
  obtain ⟨x,hx⟩ := nonempty (show 0 < mass f y by rw [m]; exact Nat.two_pow_pos _)
  have d := (e i u x (sub hx)).1 (.inl ⟨.inl rfl,hx⟩)
  exact ⟨_,u,_,sub hx,fun eq => hi (eq.symm ▸ hx),by omega⟩

abbrev Graph := ℕ → ℕ → Prop
def Separates (f : Profile) (s : Names) (n : ℕ) (q : Graph) : Prop :=
  ∀ r t, Tree f r n s → Tree f t n s → Diff s r t →
    ∃ x ∈ s, ∃ z ∈ s, q x z ∧ r x z ≠ t x z

open Classical in
noncomputable def pool (f : Profile) (s : Names) (q : Graph) (i j : ℕ) :=
  s.filter (fun x => x ≠ i ∧ x ≠ j ∧ f x ≤ f i ∧ ¬ q i x ∧ ¬ q j x)

theorem mem_pool {q : Graph} {x : ℕ} : x ∈ pool f s q i j ↔
    x ∈ s ∧ x ≠ i ∧ x ≠ j ∧ f x ≤ f i ∧ ¬ q i x ∧ ¬ q j x := by
  simp [pool]

theorem separating_iff {q : Graph} (full : mass f s = 2^n)
    (sym : ∀ x z, q x z → q z x) :
    Separates f s n q ↔ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = f j →
      mass f (pool f s q i j) < 2^(f i+1) := by
  constructor
  · intro sep i hi j hj ne same
    by_contra! ge
    obtain ⟨y,sub,tot⟩ := fill ge
      (fun x hx => pow_dvd_pow 2 (Nat.le.step (mem_pool.mp hx).2.2.2.1))
    have info := fun x hx => mem_pool.mp (sub (x := x) hx)
    have rect : Rect f s i j y := ⟨hi,hj,ne,same,fun _ h => (info _ h).1,
      fun h => (info _ h).2.1 rfl,fun h => (info _ h).2.2.1 rfl,
      fun _ h => (info _ h).2.2.2.1,tot⟩
    obtain ⟨r,t,hr,ht,e⟩ := attain full rect
    obtain ⟨x,hx,z,hz,qxz,diff⟩ := sep r t hr ht (rect.diff e)
    apply diff
    apply (e x hx z hz).2
    rintro (⟨rfl|rfl,h⟩|⟨rfl|rfl,h⟩)
    · exact (info _ h).2.2.2.2.1 qxz
    · exact (info _ h).2.2.2.2.2 qxz
    · exact (info _ h).2.2.2.2.1 (sym _ _ qxz)
    · exact (info _ h).2.2.2.2.2 (sym _ _ qxz)
  · intro good r t hr ht diff
    obtain ⟨i,j,y,⟨hi,hj,ne,same,sub,ni,nj,bd,tot⟩,edges⟩ := containment hr ht diff
    by_contra! no
    have below : y ⊆ pool f s q i j := by
      intro x hx
      exact mem_pool.mpr ⟨sub hx,fun h => ni (h ▸ hx),fun h => nj (h ▸ hx),bd x hx,
        fun h => edges i x (.inl ⟨.inl rfl,hx⟩) (no _ hi _ (sub hx) h),
        fun h => edges j x (.inl ⟨.inr rfl,hx⟩) (no _ hj _ (sub hx) h)⟩
    have le : mass f y ≤ mass f (pool f s q i j) := sum_le_sum_of_subset below
    exact (good _ hi _ hj ne same).not_ge (tot ▸ le)

theorem mass_ext (ha : a ⊆ b) (eq : mass f a = mass f b) : a = b := by
  have h : b \ a = ∅ := by
    by_contra ne
    have := positive (f := f) (ne_empty_iff_nonempty.mp ne)
    have := tail_mass f ha
    omega
  simpa [h] using union_sdiff_of_subset ha

theorem Rect.two (h : Rect f s i j y) : ∃ u ∈ y, ∃ v ∈ y, u ≠ v := by
  obtain ⟨_,_,_,_,_,_,_,bd,tot⟩ := h
  obtain ⟨a,b,d,rfl,e,g⟩ := split_mass tot bd
  obtain ⟨x,hx⟩ := nonempty (show 0 < mass f a by rw [e]; exact Nat.two_pow_pos _)
  obtain ⟨z,hz⟩ := nonempty (show 0 < mass f b by rw [g]; exact Nat.two_pow_pos _)
  exact ⟨x,mem_union_left _ hx,z,mem_union_right _ hz,fun p => disjoint_left.mp d hx (p.symm ▸ hz)⟩

theorem pair_mass (ne : i ≠ j) (e : f i = f j) :
    mass f {i,j} = 2^(f i+1) := by simp [mass,ne,e,twice]

set_option maxHeartbeats 600000 in
theorem minimal {u v : ℕ} (h : Rect f s i j a) (g : Rect f s u v b)
    (sub : ∀ x z, Edge u v b x z → Edge i j a x z) :
    ∀ x z, Edge i j a x z → Edge u v b x z := by
  obtain ⟨w,hw,o,ho,wo⟩ := g.two
  obtain ⟨_,_,ij,e,_,ni,nj,_,ta⟩ := h
  obtain ⟨_,_,uv,d,_,nu,nv,_,tb⟩ := g
  have eu (x) (hx : x ∈ b) := sub u x (.inl ⟨.inl rfl,hx⟩)
  have ev (x) (hx : x ∈ b) := sub v x (.inl ⟨.inr rfl,hx⟩)
  by_cases p : u = i ∨ u = j
  · have na : u ∉ a := by grind
    have ba : b ⊆ a := by
      intro x hx
      specialize eu x hx
      unfold Edge at eu
      grind only
    have wa := ba hw
    have vw := ev w hw
    unfold Edge at vw
    have hpair : (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by grind
    have ee : f u = f i := by grind
    have eq := mass_ext ba (tb.trans (by rw [ee,ta]))
    rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [eq] <;> unfold Edge <;> grind only
  · have hs : b ⊆ ({i,j} : Names) := by
      intro x hx
      specialize eu x hx
      unfold Edge at eu
      simp only [mem_insert,mem_singleton]
      grind only
    have ws := hs hw
    have os := hs ho
    simp only [mem_insert,mem_singleton] at ws os
    have beq : b = ({i,j} : Names) := by
      apply Subset.antisymm hs
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      grind
    have eq : f i = f u := by
      rw [beq,pair_mass ij e] at tb
      have := Nat.pow_right_injective (by decide : 1 < 2) tb
      omega
    have ew := eu w hw
    have fw := ev w hw
    unfold Edge at ew fw
    have us : ({u,v} : Names) ⊆ a := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      grind
    have ae := mass_ext us (by rw [pair_mass uv d,ta,eq])
    rw [beq,← ae]
    simp only [Edge,mem_insert,mem_singleton]
    grind only

end Canopy
