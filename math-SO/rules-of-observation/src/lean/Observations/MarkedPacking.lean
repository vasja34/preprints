import Observations.Ray

/-! Feed one dummy size to the ordinary packing theorem. It reserves
exactly the required dyadic space. The width is charged back to the
actual test in the resulting tree. -/
namespace Observations.Examples

def tagSize (m : Nat) := 2 * slots (m+1) - 1

def places (m i : Nat) := if i = tagSize m then m+3 else i+1
def height (m i : Nat) := if i = tagSize m then m-1 else i
def tagged (m : Nat) (s : List Nat) := decide (tagSize m ∈ s)

def replaceTag (m : Nat) : Tree → Query Bool
  | .leaf i => if i = tagSize m then missingB m else block i
  | .fork a b => .parts (replaceTag m a) (replaceTag m b)

variable {m c k t : Nat} {s : List Nat} {tr : Tree}

theorem tag_bounds (m : Nat) : m < tagSize m ∧ tagSize m + 1 = 2 * slots (m+1) := by
  have := slots_big (m+1)
  unfold tagSize
  omega

theorem tag_space (m : Nat) : slots (tagSize m) = 2 * slots (m+1) := by
  obtain ⟨h,p⟩ := tag_bounds m
  refine Nat.le_antisymm ?_ (by rw [← p]; exact slots_big _)
  have a : 2 * slots (m+1) = 2 ^ ((m+1).log2+1+1) := by
    rw [Nat.pow_succ,Nat.mul_comm 2]; rfl
  rw [a]
  exact (slots_le (by omega : 0 < tagSize m)).mpr (Nat.le_of_eq (p.trans a))

theorem tag_append (m : Nat) (s w : List Nat) :
    tagged m (s++w) = (tagged m s || tagged m w) := by
  simp [tagged]

theorem replace_sound (hm : 2 ≤ m) (p : Plan (tagSize m+1) c k t tr)
    (valid : ∀ i ∈ leaves tr, i < m ∨ i = tagSize m) :
    Allowed AnySide ((leaves tr).map (places m)).sum t (replaceTag m tr) ∧
      Crest m ((leaves tr).map (height m)).sum (tagged m (leaves tr)) (replaceTag m tr) := by
  induction p with
  | @leaf n _ _ l _ _ h =>
    have v := valid n (by simp [leaves])
    by_cases f : n = tagSize m
    · subst n
      simp only [leaves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        replaceTag,places,height,↓reduceIte]
      rw [show tagged m [tagSize m] = true by simp [tagged]]
      exact ⟨missing_cost hm (by rw [← (tag_bounds m).2]; exact h),missing_crest hm⟩
    have d : tagSize m ≠ n := Ne.symm f
    simp only [leaves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      replaceTag,places,height,f,↓reduceIte]
    rw [show tagged m [n] = false by simp [tagged,d]]
    exact ⟨block_budget _ l ((slots_le l).mpr h),plain_crest l (v.resolve_right f)⟩
  | fork _ _ _ a b =>
    rw [leaves] at valid
    obtain ⟨i,g⟩ := a (fun x h => valid x (List.mem_append_left _ h))
    obtain ⟨j,q⟩ := b (fun x h => valid x (List.mem_append_right _ h))
    simp only [leaves,replaceTag,List.map_append,List.sum_append,tag_append]
    exact ⟨.parts i j,crest_join g q⟩

theorem plain_places (p : Valid m s) :
    (s.map (places m)).sum = cost s ∧ (s.map (height m)).sum = s.sum := by
  induction s with
  | nil => simp [cost]
  | cons i s ih =>
    obtain ⟨⟨_,h⟩,v⟩ := valid_cons.mp p
    have f := (tag_bounds m).1
    have a : i ≠ tagSize m := by omega
    simp only [List.map_cons,List.sum_cons,cost_cons,places,height,a,↓reduceIte,
      (ih v).1,(ih v).2,true_and]

theorem buy_ray (hm : 2 ≤ m) (hc : m ≤ c) (h : Fee m c k t) :
    ∃ q, Allowed AnySide k t q ∧ Crest m c true q := by
  obtain ⟨s,v,g,l,d⟩ := h
  have f := (tag_bounds m).1
  have a : Valid (tagSize m + 1) (tagSize m :: s) := by
    rw [valid_cons]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    intro i p
    have := v i p
    omega
  have b : space (tagSize m :: s) ≤ 2^t := by rw [space_cons,tag_space]; exact d
  obtain ⟨u,r,p⟩ := (fixed_pack (by simp) a).mp b
  have v' (i) (z : i ∈ leaves u) : i < m ∨ i = tagSize m := by
    rcases List.mem_cons.mp (p.mem_iff.mp z) with e|e
    · exact .inr e
    exact .inl (v i e).2
  obtain ⟨e,j⟩ := replace_sound hm r v'
  have y : tagged m (leaves u) = true := decide_eq_true (p.mem_iff.mpr (by simp))
  obtain ⟨i,w⟩ := plain_places v
  rw [perm_sum (p.map (places m)),List.map_cons,List.sum_cons,i,
    show places m (tagSize m) = m+3 by simp [places]] at e
  rw [perm_sum (p.map (height m)),List.map_cons,List.sum_cons,w,
    show height m (tagSize m) = m-1 by simp [height],show m-1+s.sum=c by omega,y] at j
  exact ⟨_,.raise e l (Nat.le_refl _),j⟩

end Observations.Examples
