import Std

/-! The cost of a marker block and the two constraints on a single cut. -/
namespace Observations

def slots (i : Nat) := 2 ^ (i.log2 + 1)
def space (s : List Nat) := (s.map slots).sum
def cost (s : List Nat) := s.sum + s.length
def Valid (m : Nat) (s : List Nat) := ∀ i ∈ s, 0 < i ∧ i < m

def Fits (m c k t : Nat) (s : List Nat) :=
  Valid m s ∧ s.sum = c ∧ cost s ≤ k ∧ space s ≤ 2^t

def Feasible (m c k t : Nat) := ∃ s, Fits m c k t s

variable {i j m c k t n : Nat} {s : List Nat}

theorem slots_le (h : 0 < i) : slots i ≤ 2^t ↔ i+1 ≤ 2^t := by
  rw [slots,Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  exact Nat.log2_lt (by omega)

theorem slots_big (i : Nat) : i+1 ≤ slots i := Nat.lt_log2_self

theorem slots_mono (h : 0 < i) (l : i ≤ j) : slots i ≤ slots j :=
  (slots_le (t:=j.log2+1) h).mpr (Nat.le_trans (Nat.add_le_add_right l 1) (slots_big _))

theorem slots_divide (e : slots i ≤ slots j) : slots i ∣ slots j :=
  Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e)

theorem sum_nil : space [] = 0 := rfl

theorem space_cons (i : Nat) (s : List Nat) : space (i :: s) = slots i + space s := by
  simp [space]

theorem cost_cons (i : Nat) (s : List Nat) : cost (i :: s) = i+1 + cost s := by
  simp only [cost,List.sum_cons,List.length_cons]; omega

theorem cost_append (s u : List Nat) : cost (s ++ u) = cost s + cost u := by
  simp only [cost,List.sum_append,List.length_append]; omega

theorem space_append (s u : List Nat) : space (s ++ u) = space s + space u := by
  simp [space]

theorem space_lower (s : List Nat) : cost s ≤ space s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih => rw [cost_cons,space_cons]; exact Nat.add_le_add (slots_big i) ih

theorem valid_cons : Valid m (i :: s) ↔ (0 < i ∧ i < m) ∧ Valid m s := by
  simp [Valid]

theorem valid_append {u : List Nat} : Valid m (s ++ u) ↔ Valid m s ∧ Valid m u := by
  unfold Valid
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left _ ha),
      fun a ha => h a (List.mem_append_right _ ha)⟩
  · rintro ⟨l,r⟩ a ha
    exact (List.mem_append.mp ha).elim (l a) (r a)

theorem cut_shorter (p : Valid m s) (h : n ≤ s.sum) :
    ∃ u, Valid m u ∧ u.sum = n ∧ cost u ≤ cost s ∧ space u ≤ space s := by
  induction s generalizing n with
  | nil =>
    have hn : n = 0 := by simpa using h
    exact ⟨[],p,hn.symm,Nat.le_refl _,Nat.le_refl _⟩
  | cons i s ih =>
    obtain ⟨⟨li,ui⟩,ps⟩ := valid_cons.mp p
    rw [List.sum_cons] at h
    by_cases h0 : n = 0
    · exact ⟨[],by simp [Valid],h0.symm,Nat.zero_le _,Nat.zero_le _⟩
    by_cases le : n ≤ i
    · refine ⟨[n],by simp [Valid]; omega,by simp,?_,?_⟩
      · rw [cost_cons,cost_cons]; unfold cost; simp; omega
      · rw [space_cons,space_cons,sum_nil]
        have := slots_mono (by omega : 0 < n) le
        omega
    obtain ⟨u,p',e,l,a⟩ := ih ps (by omega : n-i ≤ s.sum)
    refine ⟨i :: u,valid_cons.mpr ⟨⟨li,ui⟩,p'⟩,?_,?_,?_⟩
    · rw [List.sum_cons]; omega
    · rw [cost_cons,cost_cons]; omega
    · rw [space_cons,space_cons]; omega

theorem weaken_cut {a b u : Nat} (f : Feasible m c k t) (e : a ≤ c) (l : k ≤ b) (w : t ≤ u) :
    Feasible m a b u := by
  obtain ⟨s,v,r,g,z⟩ := f
  obtain ⟨q,qv,eq,l',w'⟩ := cut_shorter v (by omega : a ≤ s.sum)
  have := Nat.pow_le_pow_right (by decide : 0 < 2) w
  exact ⟨q,qv,eq,by omega,by omega⟩

theorem single_block (p : c < m) (h : c+1 ≤ k) (w : c+1 ≤ 2^t) :
    Feasible m c k t := by
  by_cases f : c = 0
  · exact ⟨[],by simp [Valid],f.symm,Nat.zero_le _,Nat.zero_le _⟩
  refine ⟨[c],by simp [Valid]; omega,by simp,by simpa [cost] using h,?_⟩
  rw [space_cons,sum_nil,Nat.add_zero]
  exact (slots_le (by omega)).mpr w

theorem join_cut {a b i j : Nat} (p : Feasible m a i t) (q : Feasible m b j t) :
    Feasible m (a+b) (i+j) (t+1) := by
  obtain ⟨s,v,e,h,w⟩ := p
  obtain ⟨u,v',e',h',w'⟩ := q
  refine ⟨s ++ u,valid_append.mpr ⟨v,v'⟩,?_,?_,?_⟩
  · rw [List.sum_append,e,e']
  · rw [cost_append]; omega
  · rw [space_append,Nat.pow_succ]; omega

theorem cost_limit (f : Feasible m c k t) (hc : 0 < c) :
    c+1 ≤ k ∧ c+1 ≤ 2^t := by
  obtain ⟨s,_,e,l,h⟩ := f
  have g := space_lower s
  have : 0 < s.length := by
    cases s with
    | nil => simp at e; omega
    | cons i s => simp
  unfold cost at l g; omega

end Observations
