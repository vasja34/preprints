import Observations.Activation

/-! From pair separation to all finite labelled readings. Conjunction
and disjunction use the same bounds for every instance. -/
namespace Observations
variable {α : Type} {M : Menu α} {m k t : Nat} {P : α → Prop}
variable {xs ys : List (Obj α)} {x y : Obj α} {q r : Query α}

def FitsSigns (M : Menu α) (m : Nat) (P : α → Prop) (k t : Nat)
    (xs ys : List (Obj α)) :=
  ∃ q, Allowed P k t q ∧ (∀ x ∈ xs, Yes M m q x) ∧ ∀ y ∈ ys, ¬Yes M m q y

def either (q r : Query α) := Query.neg (.both (.neg q) (.neg r))

theorem either_admit (p : Allowed P k t q) (g : Allowed P k t r) :
    Allowed P k t (either q r) := .neg (.both (.neg p) (.neg g))

theorem either_read : Yes M m (either q r) x ↔ Yes M m q x ∨ Yes M m r x := by
  simp only [either,Yes]
  exact ⟨fun h => Classical.byContradiction (fun e => h
    ⟨fun a => e (.inl a),fun b => e (.inr b)⟩),fun a b => a.elim b.1 b.2⟩

theorem isolate_yes (p : 0 < k) (g : ∀ y ∈ ys, Separates M m P k t x y) :
    ∃ q, Allowed P k t q ∧ Yes M m q x ∧ ∀ y ∈ ys, ¬Yes M m q y := by
  induction ys with
  | nil => exact ⟨.top,.raise .top p (Nat.zero_le _),trivial,by simp⟩
  | cons y ys ih =>
    obtain ⟨q,b,l,r⟩ := g y (by simp)
    obtain ⟨u,h,d,f⟩ := ih (fun v e => g v (by simp [e]))
    refine ⟨_,.both b h,⟨l,d⟩,?_⟩
    intro z e a
    rcases List.mem_cons.mp e with rfl|s
    · exact r a.1
    exact f _ s a.2

theorem interpolate (p : 0 < k) :
    FitsSigns M m P k t xs ys ↔ ∀ x ∈ xs, ∀ y ∈ ys, Separates M m P k t x y := by
  constructor
  · rintro ⟨q,b,l,r⟩ x hx y hy
    exact ⟨q,b,l x hx,r y hy⟩
  intro g
  induction xs with
  | nil =>
    exact ⟨.neg .top,.neg (.raise .top p (Nat.zero_le _)),by simp,
      fun _ _ h => h trivial⟩
  | cons x xs ih =>
    obtain ⟨q,b,l,r⟩ := isolate_yes p (g x (by simp))
    obtain ⟨u,h,d,f⟩ := ih (fun v e => g v (by simp [e]))
    refine ⟨_,either_admit b h,?_,?_⟩
    · intro z e
      apply either_read.mpr
      rcases List.mem_cons.mp e with rfl|s
      · exact .inl l
      exact .inr (d z s)
    exact fun y e a => (either_read.mp a).elim (r y e) (f y e)

theorem finite_price {c : Nat} (p : 0 < k) (hm : 2 ≤ m) (hc : m ≤ c)
    (l : ∀ x ∈ xs, x.level = c) (r : ∀ y ∈ ys, y.level = c) :
    FitsSigns M m AnySide k t xs ys ↔
      ∀ x ∈ xs, ∀ y ∈ ys, ¬State M x.side y.side ∧ Feasible m c k t := by
  rw [interpolate p]
  have point (x) (a : x ∈ xs) (y) (b : y ∈ ys) :
      Separates M m AnySide k t x y ↔ ¬State M x.side y.side ∧ Feasible m c k t := by
    have hx := l _ a
    have hy := r _ b
    rw [all_pairs (by omega) (by omega) (by omega),hx]
  exact ⟨fun h x a y b => (point x a y b).mp (h _ a _ b),
    fun h x a y b => (point x a y b).mpr (h _ a _ b)⟩

theorem finite_restricted (hm : 2 ≤ m) (d : m+2 ≤ 2^t)
    (l : ∀ x ∈ xs, x.level = m) (r : ∀ y ∈ ys, y.level = m) :
    FitsSigns M m P (m+2) t xs ys ↔
      ∀ x ∈ xs, ∀ y ∈ ys, ¬State M x.side y.side ∧ (Reach M P x ∨ Reach M P y) := by
  rw [interpolate (by omega)]
  constructor
  · intro h x a y b
    have e := (l x a).trans (r y b).symm
    have s := h _ a _ b
    have u : ¬ State M x.side y.side := fun p =>
      genuine_difference s ((high_iff (Nat.le_of_eq (l x a).symm)).mpr ⟨e,p⟩)
    exact ⟨u,((restricted_depth hm (l _ a) (r _ b) u).mp s).2⟩
  intro h x a y b
  obtain ⟨u,q⟩ := h _ a _ b
  exact (restricted_depth hm (l _ a) (r _ b) u).mpr ⟨d,q⟩

end Observations
