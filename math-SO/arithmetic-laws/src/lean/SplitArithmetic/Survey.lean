import SplitArithmetic.FiniteAnswers

/-! For a fixed unknown level the reader can request complete matrix
images and spectrum membership. Even if both arrive together, every
terminating transcript can also occur at a strictly larger level. -/
namespace SplitArithmetic.Survey

def reducedSet (m q : ℕ) : Set Op :=
  {A | ∃ T, permitted m T ∧ ∀ v, ∃ w : Plane, act A v = act T v + (q:ℤ) • w}

theorem transport_set {m n q : ℕ} (h : simulates m n q) :
    reducedSet m q ⊆ reducedSet n q := by
  rintro A ⟨T,t,f⟩
  obtain ⟨S,s,g⟩ := h T t
  refine ⟨S,s,fun v => ?_⟩
  obtain ⟨u,r⟩ := f v
  obtain ⟨w,b⟩ := g v
  exact ⟨u-w, by rw [b,r,smul_sub]; abel⟩

abbrev Report := Prop × Set Op
def observe (m k : ℕ) : Report := (spectrum m k, reducedSet m k)

theorem joint (m : ℕ) (s : Finset ℕ) (p : 0 ∉ s) :
    ∃ n, m < n ∧ ∀ k ∈ s, observe m k = observe n k := by
  obtain ⟨n,g,h⟩ := finite_list m s p
  refine ⟨n,g,fun k t => ?_⟩
  obtain ⟨a,b,c⟩ := h k t
  exact Prod.ext (propext a) (Set.Subset.antisymm (transport_set b) (transport_set c))

variable {α : Type}

abbrev Observer (α : Type) := List Report → α ⊕ {k : ℕ // 0 < k}

inductive Ended (m : ℕ) (p : Observer α) : List Report → α → Prop
  | finish {h x} (f : p h = .inl x) : Ended m p h x
  | learn {h x k} (f : p h = .inr k) (g : Ended m p (observe m k :: h) x) :
      Ended m p h x

theorem history {p : Observer α} {m x h} (g : Ended m p h x) :
    ∃ s : Finset ℕ, 0 ∉ s ∧
      ∀ n, (∀ k ∈ s, observe m k = observe n k) → Ended n p h x := by
  induction g with
  | finish f => exact ⟨∅,by simp,fun _ _ => .finish f⟩
  | @learn h x k f _ ih =>
    obtain ⟨s,z,u⟩ := ih
    refine ⟨insert k.val s,by simp [z,k.property.ne],fun n a => .learn f ?_⟩
    rw [← a _ (Finset.mem_insert_self k.val s)]
    exact u n (fun j r => a _ (Finset.mem_insert_of_mem r))

theorem larger {p : Observer α} {m x} (g : Ended m p [] x) :
    ∃ n, m < n ∧ Ended n p [] x := by
  obtain ⟨s,z,h⟩ := history g
  obtain ⟨n,a,b⟩ := joint m s z
  exact ⟨n,a,h n b⟩

end SplitArithmetic.Survey
