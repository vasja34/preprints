import SplitArithmetic.Shell

/-! A finite certificate for one order, with no uniform stopping budget
when the discriminant is unbounded. -/
namespace SplitArithmetic
variable {t n R : ℤ}

theorem row_gap (h : reduced t n) (b : R < n) : offAxis t n R = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨x,y⟩ ⟨g,e⟩
  have k := first_row h (x:=x) (y:=y) g (e.le.trans b.le)
  exact b.ne (e.symm.trans k.2.2)

theorem even_points (h : 1 ≤ n) :
    offAxis 0 n n = {(0,1),(0,-1)} := by
  ext ⟨x,y⟩
  simp only [offAxis, Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨g,e⟩
    have u := first_row (t:=0) ⟨Or.inl rfl,h⟩ (x:=x) (y:=y) g e.le
    simp only [neg_zero,zero_mul,or_self] at u
    tauto
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [valueAt]

theorem odd_points (h : 1 ≤ n) :
    offAxis 1 n n = {(0,1),(0,-1),(-1,1),(1,-1)} := by
  ext ⟨x,y⟩
  simp only [offAxis, Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨g,e⟩
    have u := first_row (t:=1) ⟨Or.inr rfl,h⟩ (x:=x) (y:=y) g e.le
    rcases u with ⟨rfl|rfl,rfl|rfl,_⟩ <;> simp
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [valueAt]

theorem first_excess (h : reduced t n) :
    (∀ j < n, (shell t n j).ncard = (axis j).ncard) ∧
    (shell t n n).ncard = (axis n).ncard + (if t = 0 then 2 else 4) := by
  constructor
  · intro j b
    rw [subtract_axis h,row_gap h b,Set.ncard_empty,add_zero]
  rw [subtract_axis h]
  rcases h with ⟨rfl|rfl,a⟩
  · rw [even_points a, Set.ncard_pair (by decide)]
    rfl
  rw [odd_points a, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_pair (by decide)]
  rfl

noncomputable def readShell (bins : ℤ → ℕ) (j : ℤ) :=
  4*j - (if bins j = (axis j).ncard + 2 then 0 else 1)

theorem shell_stop (h : reduced t n) :
    let bins := fun j => (shell t n j).ncard
    IsLeast {j : ℤ | (axis j).ncard < bins j} n ∧ readShell bins n = 4*n-t^2 := by
  obtain ⟨u,v⟩ := first_excess h
  constructor
  · constructor
    · change (axis n).ncard < (shell t n n).ncard
      rw [v]
      split <;> omega
    intro x g
    change (axis x).ncard < (shell t n x).ncard at g
    by_contra! p
    rw [u x p] at g
    exact (lt_irrefl _ g)
  rw [readShell, v]
  rcases h.1 with rfl|rfl <;> simp

theorem budgets_fail (H : ℤ) :
    ∃ n, reduced 0 n ∧ reduced 1 n ∧ 4*n ≠ 4*n-1 ∧
      ∀ j ≤ H, (shell 0 n j).ncard = (shell 1 n j).ncard := by
  let n := max H 0 + 1
  have a : 1 ≤ n := by unfold n; omega
  have u : reduced 0 n := ⟨Or.inl rfl,a⟩
  have v : reduced 1 n := ⟨Or.inr rfl,a⟩
  refine ⟨n,u,v,by omega,fun j h => ?_⟩
  have k : j < n := by unfold n; omega
  rw [(first_excess u).1 _ k,(first_excess v).1 _ k]

end SplitArithmetic
