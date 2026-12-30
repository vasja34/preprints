import Observations.Parity

/-! Coordinates for the single AB rule. These arguments concern
nonnegative side counts even when an input is below activation. -/
namespace Observations.Examples

/-- Equal after clamping into the integer interval [-k,k]. -/
def Ends (k a b : Int) : Prop :=
  a = b ∨ k ≤ a ∧ k ≤ b ∨ a ≤ -k ∧ b ≤ -k

/-- Equal after capping a nonnegative count at k. -/
def Cap (k a b : Int) : Prop := a = b ∨ k ≤ a ∧ k ≤ b

def pairs (u : List Bool) : Int := min (u.count A : Int) (u.count B : Int)

/-- Extra pairs made across the join, in addition to each child's pairs. -/
def crossPairs (a b : Int) : Int := max a 0 + max b 0 - max (a+b) 0

def Close (m : Nat) (k : Int) (x y : Obj Bool) : Prop :=
  x.level = y.level ∧ Ends k (balance x.side) (balance y.side) ∧
    (x.level < m → Cap k (pairs x.side) (pairs y.side))

variable {u v : List Bool} {a b c d k j : Int} {x y : Obj Bool} {m : Nat}

theorem ends_swap (h : Ends k a b) : Ends k b a := by unfold Ends at *; omega

theorem ends_cut (h : Ends k a b) (p : j ≤ k) : Ends j a b := by
  unfold Ends at *; omega

theorem ends_chain (p : 0 < k) (h : Ends k a b) (g : Ends k b c) : Ends k a c := by
  unfold Ends at *; omega

theorem close_swap (h : Close m k x y) : Close m k y x := by
  refine ⟨h.1.symm,ends_swap h.2.1, fun l => ?_⟩
  have := h.2.2 (h.1.symm ▸ l)
  unfold Cap at *
  omega

theorem close_cut (h : Close m k x y) (p : j ≤ k) : Close m j x y := by
  refine ⟨h.1,ends_cut h.2.1 p, fun l => ?_⟩
  have := h.2.2 l
  unfold Cap at *
  omega

theorem total_count (w : List Bool) : w.count A + w.count B = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.count_cons,List.count_cons,List.length_cons]
    cases a <;> simp [A,B] at * <;> omega

theorem pairs_pos (w : List Bool) : 0 ≤ pairs w := by unfold pairs; omega

theorem coords (u : List Bool) :
    (u.count A : Int) = pairs u + max (balance u) 0 ∧
    (u.count B : Int) = pairs u + max (-balance u) 0 := by
  unfold pairs balance; omega

theorem coord_perm (h : balance u = balance v) (g : pairs u = pairs v) : u.Perm v := by
  have s := coords u
  have t := coords v
  rw [h,g] at s
  apply List.perm_iff_count.mpr
  intro i
  cases i
  · change u.count B = v.count B; omega
  · change u.count A = v.count A; omega

theorem pairs_perm (h : u.Perm v) : pairs u = pairs v := by
  rw [pairs,pairs,h.count_eq A,h.count_eq B]

theorem cross_pos (a b : Int) : 0 ≤ crossPairs a b := by unfold crossPairs; omega

theorem join_pairs (u v : List Bool) :
    pairs (u ++ v) = pairs u + pairs v + crossPairs (balance u) (balance v) := by
  have l := (coords u).1
  have r := (coords v).1
  have s := (coords (u ++ v)).1
  rw [balance_add,List.count_append] at s
  unfold crossPairs; omega

theorem add_bound (w : List Bool) :
    -(w.length : Int) ≤ balance w ∧ balance w ≤ (w.length : Int) := by
  have := total_count w; unfold balance; omega

theorem shift_ends (p : 0 < k) (h : Ends (k+j) a b) (l : -j ≤ d) (r : d ≤ j) :
    Ends k (a+d) (b+d) ∧ crossPairs a d = crossPairs b d := by
  unfold Ends crossPairs at *; omega

theorem close_move (p : 0 < k) (d : Nat) (w : List Bool)
    (h : Close m (k+w.length) x y) : Close m k (shift x d w) (shift y d w) := by
  obtain ⟨e,f⟩ := shift_ends p h.2.1 (add_bound w).1 (add_bound w).2
  refine ⟨congrArg (· + d) h.1,by simpa only [shift,balance_add] using e, ?_⟩
  intro l
  change x.level + d < m at l
  have s := (close_cut h (by omega : k ≤ k+w.length)).2.2 (by omega)
  have := pairs_pos w
  have := cross_pos (balance y.side) (balance w)
  simp only [shift,join_pairs,f]
  unfold Cap at *
  omega

end Observations.Examples
