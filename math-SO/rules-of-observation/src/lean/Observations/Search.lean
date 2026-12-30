import Observations.Packing

/-! Bounded search. A row is all decisions at a fixed depth. The algorithm
can reuse the previous row with no change in its recurrence. -/
namespace Observations

def pairs (c k : Nat) :=
  (List.range c).flatMap fun a => (List.range k).map fun i => (a,i)

def combine (row : Nat → Nat → Option Tree) (c k : Nat) (p : Nat × Nat) :=
  match row p.1 p.2, row (c-p.1) (k-p.2) with
  | some l, some r => some (Tree.fork l r)
  | _, _ => none

def direct (m t c k : Nat) : Prop := 0 < c ∧ c < m ∧ c+1 ≤ k ∧ c+1 ≤ 2^t

instance directDec (m t c k : Nat) : Decidable (direct m t c k) := by
  unfold direct; infer_instance

def search (m : Nat) : Nat → Nat → Nat → Option Tree
  | 0, _, _ => none
  | t+1, c, k =>
    if direct m (t+1) c k then some (.leaf c)
    else (pairs c k).findSome? (combine (search m t) c k)

variable {m t c k a i : Nat} {tr : Tree}

theorem pairs_iff : (a,i) ∈ pairs c k ↔ a < c ∧ i < k := by
  simp [pairs]

theorem found_split {row : Nat → Nat → Option Tree} {p : Nat × Nat}
    (h : combine row c k p = some tr) :
    ∃ l r, row p.1 p.2 = some l ∧ row (c-p.1) (k-p.2) = some r ∧ tr = .fork l r := by
  unfold combine at h
  split at h <;> simp_all

theorem search_sound (e : search m t c k = some tr) : Plan m c k t tr := by
  induction t generalizing c k tr with
  | zero => simp [search] at e
  | succ t ih =>
    rw [search] at e
    split at e
    · rename_i h
      obtain ⟨a,b,i,j⟩ := h
      cases e; exact .leaf a b i j
    · obtain ⟨u,p,v,h,g,_⟩ := List.findSome?_eq_some_iff.mp e
      obtain ⟨a,i⟩ := p
      have mem : (a,i) ∈ pairs c k := by rw [h]; simp
      have b := pairs_iff.mp mem
      obtain ⟨l,r,f,w,u'⟩ := found_split g
      have l' := ih f
      have r' := ih w
      change Plan m a i t l at l'
      change Plan m (c-a) (k-i) t r at r'
      have p := Plan.fork (k:=k) l' r' (by omega)
      rw [show a+(c-a) = c by omega] at p
      rw [u']; exact p

theorem search_complete (p : Plan m c k t tr) : search m t c k ≠ none := by
  induction t generalizing c k tr with
  | zero =>
    cases p with
    | leaf a _ _ e => simp only [Nat.pow_zero] at e; omega
  | succ t ih =>
    rw [search]
    split
    · simp
    rename_i no
    cases p with
    | leaf a b i j => exact False.elim (no ⟨a,b,i,j⟩)
    | @fork a b i j _ l r k h₁ h₂ le =>
      have pb := plan_pos h₂
      have pj := plan_cost h₂
      have nz := ih h₁
      have nz' := ih (plan_raise h₂ (by omega : j ≤ k-i) (Nat.le_refl _))
      intro miss
      have f := List.findSome?_eq_none_iff.mp miss (a,i)
        (pairs_iff.mpr ⟨by omega,by omega⟩)
      simp only [combine,Nat.add_sub_cancel_left] at f
      cases h : search m t a i <;> cases h' : search m t b (k-i) <;> simp_all

theorem search_iff (h : 0 < c) : search m t c k ≠ none ↔ Feasible m c k t := by
  constructor
  · intro n
    cases e : search m t c k with
    | none => exact False.elim (n e)
    | some r => exact flatten_plan (search_sound e)
  · intro f
    obtain ⟨_,p⟩ := pack f h
    exact search_complete p

end Observations
