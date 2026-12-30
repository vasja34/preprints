import Observations.Width

/-! At the threshold the two separate optima are compatible.
At a higher level they need not be. -/
namespace Observations
variable {α : Type} {M : Menu α} {x y : Obj α} {m c i k t : Nat}

theorem two_or_more (hm : 2 ≤ m) (hc : m ≤ c) (h : Feasible m c k t) :
    c+2 ≤ k ∧ c+2 ≤ 2^t := by
  obtain ⟨s,v,e,l,w⟩ := h
  have a := block_count v
  have b : 2 ≤ s.length := by
    by_cases g : s.length ≤ 1
    · have := Nat.mul_le_mul_right (m-1) g
      rw [Nat.one_mul] at this
      omega
    exact Nat.lt_of_not_ge g
  have := space_lower s
  unfold cost at *
  omega

theorem threshold_cut (hm : 2 ≤ m) :
    Feasible m m k t ↔ m+2 ≤ k ∧ m+2 ≤ 2^t := by
  refine ⟨two_or_more hm (Nat.le_refl _),?_⟩
  rintro ⟨b,l⟩
  cases t with
  | zero => rw [Nat.pow_zero] at l; omega
  | succ t =>
    rw [Nat.pow_succ] at l
    have a := single_block (by omega : m/2 < m) (Nat.le_refl _)
      (by omega : m/2+1 ≤ 2^t)
    have f := single_block (by omega : m-m/2 < m) (Nat.le_refl _)
      (by omega : m-m/2+1 ≤ 2^t)
    exact weaken_cut (join_cut a f) (by omega) (by omega) (Nat.le_refl _)

theorem threshold_price (hm : 2 ≤ m) (hx : x.level = m) (hy : y.level = m)
    (u : ¬State M x.side y.side) :
    Separates M m AnySide k t x y ↔ m+2 ≤ k ∧ m+2 ≤ 2^t := by
  rw [price (by omega) (by omega) (by omega) u,hx]
  exact threshold_cut hm

theorem four_sizes (h : 0 < i) (u : i < 5) : 4*i ≤ 2*(i+1) + slots i := by
  have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

theorem four_sum {s : List Nat} (v : Valid 5 s) :
    4*s.sum ≤ 2*cost s + space s := by
  induction s with
  | nil => simp [space,cost]
  | cons i s ih =>
    obtain ⟨⟨a,b⟩,h⟩ := valid_cons.mp v
    have := ih h
    have := four_sizes a b
    rw [List.sum_cons,cost_cons,space_cons]; omega

theorem conflict : ¬Feasible 5 12 15 4 ∧ Feasible 5 12 16 4 ∧ Feasible 5 12 15 5 := by
  refine ⟨?_,⟨[3,3,3,3],by simp [Valid],by decide,by decide,by decide⟩,
    ⟨[4,4,4],by simp [Valid],by decide,by decide,by decide⟩⟩
  rintro ⟨s,v,e,l,w⟩
  have := four_sum v
  omega

theorem two_markers : ∀ k t, Feasible 2 4 k t ↔ 8 ≤ k ∧ 3 ≤ t := by
  intro k t
  constructor
  · intro h
    obtain ⟨s,v,e,l,w⟩ := h
    have g := block_count v
    rw [show 2-1 = 1 from rfl,Nat.mul_one] at g
    have := space_lower s
    unfold cost at *
    exact ⟨by omega,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)⟩
  · rintro ⟨b,w⟩
    have p : Feasible 2 4 8 3 := ⟨[1,1,1,1],by simp [Valid],by decide,by decide,by decide⟩
    exact weaken_cut p (Nat.le_refl _) b w

end Observations
