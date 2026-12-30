import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Joint

/-- thm:cells|Nonnegative integer counts for the three other cell states -/
def Feasible (N a b t : ℕ) : Prop :=
  ∃ x y z : ℕ, t + x = a ∧ t + y = b ∧ t + x + y + z = N

/-- thm:cells|Exactly the attainable overlap counts -/
theorem interval (N a b t : ℕ) :
    Feasible N a b t ↔ a + b - N ≤ t ∧ t ≤ min a b := by
  constructor
  · rintro ⟨x,y,z,h,k,m⟩
    omega
  · intro h
    exact ⟨a-t,b-t,N+t-(a+b),by omega,by omega,by omega⟩

/-- thm:cells|Adding a same-cell intersection forces all remaining counts -/
theorem fill (N a b t x y z : ℕ) (u : t+x = a) (v : t+y = b)
    (w : t+x+y+z = N) : x = a-t ∧ y = b-t ∧ z = N+t-(a+b) := by omega

/-- thm:cells|A weighted target for the ordered states both, first, second, neither -/
def score (N a b t r s u v : ℤ) := t*r + (a-t)*s + (b-t)*u + (N+t-a-b)*v

/-- thm:cells|Which scores still agree when the overlap changes -/
theorem contrast (N a b t d r s u v : ℤ) (h : t ≠ d) :
    score N a b t r s u v = score N a b d r s u v ↔ r - s - u + v = 0 := by
  have e : score N a b t r s u v - score N a b d r s u v =
      (t-d) * (r-s-u+v) := by unfold score; ring
  rw [← sub_eq_zero, e, mul_eq_zero, sub_eq_zero, or_iff_right h]

/-- sec:question|The number of mixed cells follows once the overlap is retained -/
theorem mixed (a b t x y : ℕ) (u : t + x = a) (v : t + y = b) :
    x + y = a+b-2*t := by omega

/-- sec:question|The opening interval and a changed observation -/
theorem opening (t : ℕ) :
    (Feasible 4 2 2 t ↔ t ≤ 2) ∧ (Feasible 4 3 2 t ↔ 1 ≤ t ∧ t ≤ 2) ∧
    (Feasible 4 4 2 t ↔ t = 2) := by
  simp only [interval]
  omega

/-- thm:factor|A target descends to the set of actually observed records -/
theorem factor {X Y Z : Type} (D : X → Y) (T : X → Z) :
    (∀ u v, D u = D v → T u = T v) ↔
    ∃ g : {y // ∃ u, D u = y} → Z, ∀ u, g ⟨D u, u, rfl⟩ = T u := by
  constructor
  · intro h
    refine ⟨fun y => T (Classical.choose y.2), fun u => ?_⟩
    exact h _ _ (Classical.choose_spec (show ∃ x, D x = D u from ⟨u,rfl⟩))
  · rintro ⟨g,h⟩ u v e
    rw [← h u, ← h v]
    exact congrArg g (Subtype.ext e)

/-- thm:context|Equality after every indexed action -/
def Complete {X Y : Type} (D : X → Y) (act : ℕ → X → X) (u v : X) :=
  ∀ k, D (act k u) = D (act k v)

/-- thm:context|Complete agreement refines the current comparison -/
theorem current {X Y : Type} (D : X → Y) (a : ℕ → X → X)
    (z : ∀ x, a 0 x = x) (u v : X) (h : Complete D a u v) : D u = D v := by
  simpa only [z] using h 0

/-- thm:context|Stability under an additional common change -/
theorem stable {X Y : Type} (D : X → Y) (a : ℕ → X → X)
    (c : ∀ k j x, a k (a j x) = a (k+j) x) (u v : X) (h : Complete D a u v) (j : ℕ) :
    Complete D a (a j u) (a j v) := by
  intro k
  simp only [c, h (k+j)]

/-- thm:context|Every stable refinement is included in complete agreement -/
theorem maximal {X Y : Type} (D : X → Y) (a : ℕ → X → X) (R : X → X → Prop)
    (sub : ∀ u v, R u v → D u = D v)
    (keep : ∀ u v, R u v → ∀ k, R (a k u) (a k v)) :
    ∀ u v, R u v → Complete D a u v := fun u v h k => sub _ _ (keep u v h k)

/-- sec:derive|The net displacement gives a representation of the signed trades -/
theorem trades (x y z : ℤ) :
    x+y = y+x ∧ (x+y)+z = x+(y+z) ∧ x+1=x+(1+0) ∧
    x+(-1)=x+(-1+0) ∧ x+0=x+(1+(-1)) := by omega

/-- sec:derive|Every start is attained on a three-position display -/
theorem starts (i : ℤ) : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = (-1 : ℤ) % 3 := by omega

end Joint
