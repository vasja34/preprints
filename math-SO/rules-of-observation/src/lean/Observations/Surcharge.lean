import Observations.Tails
import Observations.Balanced

/-! A second resource region. One branch uses a test that forbids B,
all remaining branches carry ordinary blocks. The truncated difference
allows the lower-bound induction to pass below activation. -/
namespace Observations.Examples

def Fee (m c k t : Nat) :=
  ∃ s : List Nat, Valid m s ∧ s.sum = c - (m-1) ∧
      (m+3) + cost s ≤ k ∧ 2 * slots (m+1) + space s ≤ 2^t

variable {m c k t i j d a b : Nat}

theorem fee_weaken (p : Fee m c k t) (hc : d ≤ c) (l : k ≤ i) (r : t ≤ j) :
    Fee m d i j := by
  obtain ⟨s,v,h,z,b⟩ := p
  obtain ⟨w,u,f,g,y⟩ := cut_shorter v (by omega : d - (m-1) ≤ s.sum)
  have := Nat.pow_le_pow_right (by decide : 0 < 2) r
  exact ⟨w,u,f,by omega,by omega⟩

theorem fee_below (l : c < m) :
    Fee m c k t ↔ m+3 ≤ k ∧ 2 * slots (m+1) ≤ 2^t := by
  constructor
  · rintro ⟨_,_,_,_,_⟩
    omega
  · rintro ⟨h,f⟩
    exact ⟨[],by simp [Valid],by rw [List.sum_nil]; omega,by simpa [cost] using h,
      by simpa [space] using f⟩

theorem fee_join (p : Fee m a i t) (q : Feasible m b j t) : Fee m (a+b) (i+j) (t+1) := by
  obtain ⟨s,v,h,y,d⟩ := p
  obtain ⟨w,g,e,l,r⟩ := q
  obtain ⟨u,v',h',f,z⟩ := cut_shorter (valid_append.mpr ⟨v,g⟩)
    (by rw [List.sum_append]; omega : a+b-(m-1) ≤ (s++w).sum)
  rw [space_append] at z
  rw [cost_append] at f
  exact ⟨u,v',h',by omega,by rw [Nat.pow_succ]; omega⟩

theorem first_fee (hm : 2 ≤ m) :
    Fee m m k t ↔ m+5 ≤ k ∧ 4*(m+2) ≤ 2^t := by
  have hs := slots_big (m+1)
  constructor
  · rintro ⟨s,v,e,l,d⟩
    have h : 0 < s.length := List.length_pos_iff.mpr (by intro g; rw [g,List.sum_nil] at e; omega)
    unfold cost at l
    cases t with
    | zero => rw [Nat.pow_zero] at d; omega
    | succ t =>
      rw [Nat.pow_succ] at d
      have b := space_lower s
      unfold cost at b
      have p : (m+1).log2+1 < t :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by change slots (m+1) < _; omega)
      cases t with
      | zero => omega
      | succ t =>
        have a : slots (m+1) ≤ 2^t := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ p)
        rw [Nat.pow_succ]
        omega
  · rintro ⟨h,d⟩
    cases t with
    | zero => rw [Nat.pow_zero] at d; omega
    | succ t =>
      cases t with
      | zero => simp at d; omega
      | succ t =>
        rw [Nat.pow_succ,Nat.pow_succ] at d
        have a := (slots_le (t:=t) (by omega : 0 < m+1)).mpr (by omega)
        refine ⟨[1],by simp [Valid]; omega,by simp; omega,by simpa [cost] using h,?_⟩
        rw [space_cons,sum_nil,Nat.pow_succ,Nat.pow_succ,show slots 1 = 2 by decide]
        omega

theorem next_capacity (p : ¬ Fee m c (i+j) (t+1)) (l : c < m) (hi : 0 < i) (hj : 0 < j) :
    min i (2^t) ≤ m+1 ∧ min j (2^t) ≤ m+1 := by
  have h : ¬(m+3 ≤ i+j ∧ m+2 ≤ 2^t) := by
    rintro ⟨z,r⟩
    have w := (slots_le (t:=t) (by omega : 0 < m+1)).mpr r
    exact p ((fee_below l).mpr ⟨z,by rw [Nat.pow_succ]; omega⟩)
  omega

end Observations.Examples
