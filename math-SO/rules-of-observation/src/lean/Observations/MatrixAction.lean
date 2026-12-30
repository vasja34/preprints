import Observations.Ideals

/-! Express stability using all matrices in the given enumeration and
verify the bridge to the coordinate formulation. -/
namespace Observations.Ideals
open Tables

variable {ι : Type} [DecidableEq ι]

def Full (s : List ι) (H : (ι → Int) → Prop) :=
  H (fun _ => 0) ∧ (∀ x y, H x → H y → H (fun j => x j - y j)) ∧
  ∀ (A : ι → ι → Int) x, H x → H (fun j => dot s x (A j))

variable {s : List ι} {H : (ι → Int) → Prop}

theorem axis_action (d : s.Nodup) (u : ∀ i, i ∈ s) (p : Full s H) : Stable H := by
  obtain ⟨z,b,h⟩ := p
  refine ⟨z,?_,b,?_,?_⟩
  · intro x y i j
    have e := b _ _ i (b _ _ z j)
    simpa using e
  · intro x t z
    have a : (fun j => dot s x (fun i => t * unitAt j i)) =
        fun j => x j * t := by
      funext j
      rw [dot_scale,dot_unit d (u j),Int.mul_comm]
    exact a ▸ h (fun j i => t * unitAt j i) _ z
  intro x i j z
  have e : (fun k => dot s x (fun a => unitAt i k * unitAt j a)) =
      axis i (x j) := by
    funext k
    rw [dot_scale,dot_unit d (u j),Int.mul_comm]; rfl
  exact e ▸ h _ _ z

theorem all_actions (d : s.Nodup) (u : ∀ i, i ∈ s) (p : Stable H) : Full s H := by
  refine ⟨p.zero,p.sub,?_⟩
  intro A x h
  have e : (fun j => dot s (fun a => dot s x (A a)) (unitAt j)) =
    (fun j => dot s x (A j)) := funext fun j => dot_unit d (u j) _
  rw [← e]
  apply reassemble p
  intro i
  suffices ∀ r, H (axis i (dot r x (A i))) from this s
  intro r
  induction r with
  | nil =>
    have e : axis i (dot [] x (A i)) = fun _ => 0 := by
      funext a; simp [axis,dot,total_nil]
    exact e ▸ p.zero
  | cons j r ih =>
    have e : axis i (dot (j::r) x (A i)) =
        (fun a => axis i (x j) a * A i j + axis i (dot r x (A i)) a) := by
      funext a
      simp only [axis,dot,total_cons,Int.add_mul]
      grind
    rw [e]
    exact p.add _ _ (p.scale _ _ (p.send _ i j h)) ih

theorem matrix_stable (d : s.Nodup) (u : ∀ i, i ∈ s) :
    Full s H ↔ Stable H := ⟨axis_action d u,all_actions d u⟩

theorem matrix_subgroups (i : ι) (d : s.Nodup) (u : ∀ i, i ∈ s) :
    Full s H ↔ ∃ a : Nat, H = block a := (matrix_stable d u).trans (classify i d u)

theorem matrix_prime (i : ι) (d : s.Nodup) (u : ∀ i, i ∈ s) {p : Nat} (g : 1 < p) :
    Prime p ↔ ∀ K : (ι → Int) → Prop, Full s K → (∀ x, block p x → K x) →
      K = block 1 ∨ K = block p := by
  simp only [matrix_stable d u,prime_interval i d u g]

end Observations.Ideals
