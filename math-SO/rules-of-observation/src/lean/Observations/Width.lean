import Observations.Restriction

/-! The optima when only one resource is bounded. -/
namespace Observations

variable {α : Type} {M : Menu α} {x y : Obj α} {m c i k t : Nat} {s : List Nat}

def width (m c : Nat) := c + ((c-1) / (m-1) + 1)

theorem block_count (h : Valid m s) : s.sum ≤ s.length * (m-1) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨⟨_,l⟩,v⟩ := valid_cons.mp h
    have := ih v
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem list_to_length (v : Valid m s) (l : c ≤ s.sum) :
    ∃ u, Valid m u ∧ u.sum = c ∧ u.length ≤ s.length := by
  induction s generalizing c with
  | nil => exact ⟨[],v,Nat.le_zero.mp l |>.symm,Nat.le_refl _⟩
  | cons i s ih =>
    obtain ⟨⟨a,b⟩,g⟩ := valid_cons.mp v
    rw [List.sum_cons] at l
    by_cases e : c = 0
    · exact ⟨[],by simp [Valid],e.symm,Nat.zero_le _⟩
    by_cases h : c ≤ i
    · exact ⟨[c],by simp [Valid]; omega,by simp,by simp⟩
    obtain ⟨u,f,d,w⟩ := ih g (by omega : c-i ≤ s.sum)
    exact ⟨i :: u,valid_cons.mpr ⟨⟨a,b⟩,f⟩,by rw [List.sum_cons,d]; omega,
      Nat.succ_le_succ w⟩

theorem valid_copies {n : Nat} (h : 0 < i) (g : i < m) :
    Valid m (List.replicate n i) := by
  intro a ha
  rw [(List.eq_of_mem_replicate ha)]
  exact ⟨h,g⟩

theorem width_iff (hm : 2 ≤ m) (hc : 0 < c) :
    (∃ t, Feasible m c k t) ↔ width m c ≤ k := by
  have d : 0 < m-1 := by omega
  constructor
  · rintro ⟨t,s,v,e,b,_⟩
    have g := block_count v
    have := (Nat.div_lt_iff_lt_mul d).mpr (by omega : c-1 < s.length * (m-1))
    unfold cost at b
    unfold width
    omega
  intro a
  let n := (c-1) / (m-1) + 1
  have l : c-1 < n * (m-1) := (Nat.div_lt_iff_lt_mul d).mp (Nat.lt_succ_self _)
  have b : c ≤ (List.replicate n (m-1)).sum := by rw [List.sum_replicate_nat]; omega
  obtain ⟨u,v,e,g⟩ := list_to_length (valid_copies d (by omega : m-1 < m)) b
  rw [List.length_replicate] at g
  exact ⟨space u,u,v,e,by unfold cost; change c+n ≤ k at a; omega,
    Nat.le_of_lt Nat.lt_two_pow_self⟩

theorem least_width (hm : 2 ≤ m) (hx : m ≤ x.level) (e : x.level = y.level)
    (u : ¬State M x.side y.side) :
    (∃ t, Separates M m AnySide k t x y) ↔ width m x.level ≤ k :=
  (exists_congr fun _ => price (by omega) hx e u).trans (width_iff hm (by omega))

def span (m : Nat) := 2 ^ m.log2

theorem span_limits (hm : 2 ≤ m) : 2 ≤ span m ∧ span m ≤ m ∧ m < 2 * span m := by
  have e := Nat.lt_log2_self (n:=m)
  rw [Nat.pow_succ] at e
  unfold span
  exact ⟨by omega,Nat.log2_self_le (by omega),by omega⟩

theorem efficient (hm : 2 ≤ m) (h : i < m) :
    i * span m ≤ slots i * (span m - 1) := by
  obtain ⟨p,_,upper⟩ := span_limits hm
  have low := slots_big i
  by_cases b : slots i ≤ span m
  · have l := Nat.mul_le_mul_right (span m) low
    rw [Nat.succ_mul] at l
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have d : 2 * span m ≤ slots i := by
    unfold span slots at *
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_not_ge b)
    rw [Nat.mul_comm,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) this
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ d)
  rw [Nat.mul_right_comm 2]
  exact Nat.mul_le_mul_right _ (by omega)

theorem efficient_sum (hm : 2 ≤ m) (v : Valid m s) :
    s.sum * span m ≤ space s * (span m-1) := by
  induction s with
  | nil => simp [space]
  | cons i s ih =>
    obtain ⟨⟨_,l⟩,g⟩ := valid_cons.mp v
    rw [List.sum_cons,space_cons,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (efficient hm l) (ih g)

def capacity (m t : Nat) := 2 ^ (t-m.log2) * (span m-1)

theorem depth_iff (hm : 2 ≤ m) (b : m.log2 ≤ t) :
    (∃ k, Feasible m c k t) ↔ c ≤ capacity m t := by
  obtain ⟨p,g,_⟩ := span_limits hm
  have d : 2^(t-m.log2) * span m = 2^t := Nat.pow_sub_mul_pow 2 b
  constructor
  · rintro ⟨k,s,v,e,_,w⟩
    have l := Nat.le_trans (efficient_sum hm v) (Nat.mul_le_mul_right _ w)
    rw [e,← d,Nat.mul_right_comm (2^(t-m.log2))] at l
    exact Nat.le_of_mul_le_mul_right l (by omega)
  intro l
  let s := List.replicate (2^(t-m.log2)) (span m-1)
  have v : Valid m s := valid_copies (by omega) (by omega)
  have a : c ≤ s.sum := by rw [List.sum_replicate_nat]; exact l
  have h : slots (span m-1) ≤ span m :=
    (slots_le (t:=m.log2) (by omega : 0 < span m-1)).mpr (by change _ ≤ span m; omega)
  have e : space s ≤ 2^t := by
    simp only [s,space,List.map_replicate,List.sum_replicate_nat]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq d)
  obtain ⟨u,x,f,_,y⟩ := cut_shorter v a
  exact ⟨cost u,u,x,f,Nat.le_refl _,Nat.le_trans y e⟩

theorem least_depth (hm : 2 ≤ m) (hx : m ≤ x.level) (e : x.level = y.level)
    (u : ¬State M x.side y.side) :
    (∃ k, Separates M m AnySide k t x y) ↔ m.log2 ≤ t ∧ x.level ≤ capacity m t := by
  rw [exists_congr fun _ => price (by omega) hx e u]
  by_cases b : m.log2 ≤ t
  · exact (depth_iff hm b).trans (iff_and_self.mpr fun _ => b)
  refine ⟨?_,fun h => False.elim (b h.1)⟩
  rintro ⟨k,f⟩
  have := (cost_limit f (by omega)).2
  have := (span_limits hm).2.1
  have l : 2^m.log2 ≤ 2^t := by change span m ≤ _; omega
  exact False.elim (b ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l))

end Observations
