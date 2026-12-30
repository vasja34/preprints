import Observations.Budget

/-! Dyadic allocation. A cut is sorted only to build a tree. No sorting
assumption is imposed on an object or on the language of observations. -/
namespace Observations

inductive Tree where
  | leaf (n : Nat)
  | fork (l r : Tree)
  deriving DecidableEq, Repr

inductive Plan (m : Nat) : Nat → Nat → Nat → Tree → Prop where
  | leaf {n k t} : 0 < n → n < m → n+1 ≤ k → n+1 ≤ 2^t → Plan m n k t (.leaf n)
  | fork {a b i j t l r k} : Plan m a i t l → Plan m b j t r →
       i+j ≤ k → Plan m (a+b) k (t+1) (.fork l r)

variable {m c k t : Nat} {s u : List Nat} {tree : Tree}

theorem plan_pos (p : Plan m c k t tree) : 0 < c := by
  induction p <;> omega

theorem plan_cost (p : Plan m c k t tree) : c+1 ≤ k := by
  induction p <;> omega

theorem plan_raise {a b : Nat} (p : Plan m c k t tree) (hk : k ≤ a) (ht : t ≤ b) :
    Plan m c a b tree := by
  induction p generalizing a b with
  | leaf l h e f =>
    exact .leaf l h (by omega) (Nat.le_trans f (Nat.pow_le_pow_right (by decide) ht))
  | fork _ _ _ i j =>
    cases b with
    | zero => omega
    | succ b =>
      exact .fork (i (Nat.le_refl _) (by omega)) (j (Nat.le_refl _) (by omega)) (by omega)

theorem flatten_plan (p : Plan m c k t tree) : Feasible m c k t := by
  induction p with
  | leaf _ h l b => exact single_block h l b
  | fork _ _ h i j => exact weaken_cut (join_cut i j) (Nat.le_refl _) h (Nat.le_refl _)

theorem perm_sum (e : s.Perm u) : s.sum = u.sum := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem pos_sum (p : Valid m s) (ne : s ≠ []) : 0 < s.sum := by
  cases s with
  | nil => contradiction
  | cons i s => have h := (valid_cons.mp p).1; rw [List.sum_cons]; omega

theorem pos_space (ne : s ≠ []) : 0 < space s := by
  cases s with
  | nil => contradiction
  | cons i s => have := slots_big i; rw [space_cons]; omega

def Ordered (s : List Nat) := s.Pairwise fun a b => slots b ≤ slots a

theorem reorder (s : List Nat) : ∃ v, v.Perm s ∧ Ordered v := by
  let less := fun a b => decide (slots b ≤ slots a)
  refine ⟨s.mergeSort less,List.mergeSort_perm s less,?_⟩
  have trans : ∀ a b c, less a b = true → less b c = true → less a c = true := by
    simp only [less,decide_eq_true_eq]
    intros; omega
  have total : ∀ a b, (less a b || less b a) = true := by
    simp only [less,Bool.or_eq_true,decide_eq_true_eq]
    intros; omega
  exact (List.pairwise_mergeSort trans total s).imp (fun h => of_decide_eq_true h)

theorem exact_prefix (o : Ordered s) (n : Nat) (e : n ≤ space s)
    (fits : ∀ i ∈ s, slots i ∣ n) :
    ∃ u v, s = u ++ v ∧ space u = n := by
  induction s generalizing n with
  | nil =>
    rw [sum_nil] at e
    exact ⟨[],[],rfl,by rw [sum_nil]; omega⟩
  | cons i s ih =>
    by_cases emp : n = 0
    · exact ⟨[],_,rfl,emp.symm⟩
    have le := Nat.le_of_dvd (by omega : 0 < n) (fits i (by simp))
    obtain ⟨h,tail⟩ := List.pairwise_cons.mp o
    rw [space_cons] at e
    have d (j) (hj : j ∈ s) : slots j ∣ n-slots i :=
      Nat.dvd_sub (fits j (List.mem_cons_of_mem _ hj)) (slots_divide (h j hj))
    obtain ⟨u,v,g,l⟩ := ih tail _ (by omega : n-slots i ≤ space s) d
    exact ⟨i :: u,v,by rw [g,List.cons_append],by rw [space_cons]; omega⟩

theorem smaller_power {i : Nat} (h : slots i < 2^(t+1)) : slots i ∣ 2^t := by
  have e : i.log2+1 ≤ t := by
    apply Nat.le_of_not_gt
    intro g
    exact (Nat.not_le.mpr h) (Nat.pow_le_pow_right (by decide : 0 < 2) g)
  exact Nat.pow_dvd_pow 2 e

theorem divide_pile (o : Ordered s) (enough : space s ≤ 2^(t+1))
    (large : 2^t < space s) (long : 2 ≤ s.length) :
    ∃ u v, s = u ++ v ∧ space u ≤ 2^t ∧ space v ≤ 2^t ∧ u ≠ [] ∧ v ≠ [] := by
  have dvd (i) (mem : i ∈ s) : slots i ∣ 2^t := by
    obtain ⟨a,b,h⟩ := List.append_of_mem mem
    rw [h,List.length_append,List.length_cons] at long
    rw [h,space_append,space_cons] at enough
    apply smaller_power
    by_cases p : a = []
    · have q : b ≠ [] := by intro g; simp [p,g] at long
      have := pos_space q
      omega
    · have := pos_space p; omega
  obtain ⟨u,v,p,l⟩ := exact_prefix o _ (Nat.le_of_lt large) dvd
  rw [p,space_append] at enough large
  rw [Nat.pow_succ] at enough
  have g : 0 < 2^t := Nat.pow_pos (by decide)
  exact ⟨u,v,p,by omega,by omega,fun q => by rw [q,sum_nil] at l; omega,
    fun q => by rw [q,sum_nil] at large; omega⟩

def leaves : Tree → List Nat
  | .leaf i => [i]
  | .fork a b => leaves a ++ leaves b

theorem flatten_exact (p : Plan m c k t tree) : Fits m c k t (leaves tree) := by
  induction p with
  | leaf h l w b =>
    exact ⟨by simp [leaves,Valid,h,l],by simp [leaves],by simpa [cost,leaves] using w,
      by simpa [leaves,space] using (slots_le h).mpr b⟩
  | fork _ _ w i j =>
    obtain ⟨a,b,d,e⟩ := i
    obtain ⟨f,g,h,l⟩ := j
    rw [leaves]
    exact ⟨valid_append.mpr ⟨a,f⟩,by rw [List.sum_append,b,g],by rw [cost_append]; omega,
      by rw [space_append,Nat.pow_succ]; omega⟩

theorem pack_ordered (o : Ordered s) (v : Valid m s) (ne : s ≠ []) (h : space s ≤ 2^t) :
    ∃ u, Plan m s.sum (cost s) t u ∧ leaves u = s := by
  induction t generalizing s with
  | zero =>
    have := pos_sum v ne
    have d := space_lower s
    have g := List.length_pos_iff.mpr ne
    unfold cost at d
    simp only [Nat.pow_zero] at h
    omega
  | succ t ih =>
    by_cases small : space s ≤ 2^t
    · obtain ⟨u,p,g⟩ := ih o v ne small
      exact ⟨u,plan_raise p (Nat.le_refl _) (Nat.le_succ _),g⟩
    by_cases l : 2 ≤ s.length
    · obtain ⟨a,b,e,h1,h2,na,nb⟩ := divide_pile o h (by omega) l
      subst s
      obtain ⟨oa,ob,_⟩ := List.pairwise_append.mp o
      obtain ⟨va,vb⟩ := valid_append.mp v
      obtain ⟨x,px,ex⟩ := ih oa va na h1
      obtain ⟨y,py,ey⟩ := ih ob vb nb h2
      rw [List.sum_append,cost_append]
      exact ⟨_,.fork px py (Nat.le_refl _),by rw [leaves,ex,ey]⟩
    cases s with
    | nil => contradiction
    | cons i s =>
      have nil : s = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at l; omega)
      subst s
      obtain ⟨⟨p,u⟩,_⟩ := valid_cons.mp v
      rw [space_cons,sum_nil,Nat.add_zero] at h
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      exact ⟨_,.leaf p u (by simp [cost]) ((slots_le p).mp h),rfl⟩

theorem fixed_pack (ne : s ≠ []) (v : Valid m s) :
    space s ≤ 2^t ↔ ∃ u, Plan m s.sum (cost s) t u ∧ (leaves u).Perm s := by
  constructor
  · intro z
    obtain ⟨q,g,o⟩ := reorder s
    have r : Valid m q := fun i hi => v i (g.mem_iff.mp hi)
    have e : space q = space s := perm_sum (g.map slots)
    have b : q ≠ [] := fun x => ne (List.eq_nil_of_length_eq_zero (by rw [← g.length_eq,x]; rfl))
    obtain ⟨u,h,j⟩ := pack_ordered (t:=t) o r b (by omega)
    have w : cost q = cost s := by unfold cost; rw [perm_sum g,g.length_eq]
    rw [perm_sum g,w] at h
    exact ⟨u,h,j.symm ▸ g⟩
  · rintro ⟨u,h,l⟩
    have r := (flatten_exact h).2.2.2
    rwa [show space (leaves u) = space s from perm_sum (l.map slots)] at r

theorem pack (h : Feasible m c k t) (hc : 0 < c) : ∃ u, Plan m c k t u := by
  obtain ⟨s,v,r,l,b⟩ := h
  have ne : s ≠ [] := by intro n; rw [n,List.sum_nil] at r; omega
  obtain ⟨z,q,_⟩ := (fixed_pack ne v).mp b
  rw [r] at q
  exact ⟨z,plan_raise q l (Nat.le_refl _)⟩

end Observations
