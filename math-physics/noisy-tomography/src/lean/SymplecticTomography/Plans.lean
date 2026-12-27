import SymplecticTomography.Adversary

/-! Fixed schedules and adaptive suffixes in the same decision model. -/
noncomputable section
open Set

namespace SymplecticTomography

variable {X Q Y Z : Type} {read : Q → X → ℝ} {target : X → Y}
    {m n : ℕ} {s : Set X}

def Consistent (read : Q → X → ℝ) (qs : List Q) (t : Set X) :=
  ∀ x ∈ t, ∀ y ∈ t, ∀ q ∈ qs, read q x = read q y

/-- A fixed list identifies a target if agreement on its labelled answers forces
agreement of the target on the whole model. -/
def Fixed (read : Q → X → ℝ) (target : X → Y) (s : Set X) (qs : List Q) :=
  ∀ x ∈ s, ∀ y ∈ s, (∀ q ∈ qs, read q x = read q y) → target x = target y

theorem scheduled (qs : List Q)
    (h : ∀ t ⊆ s, Consistent read qs t → Solves read target n t) :
    Solves read target (n + qs.length) s := by
  induction qs generalizing s with
  | nil => exact h s Subset.rfl fun _ _ _ _ q hq => by simp at hq
  | cons q qs ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply Solves.ask q
    intro a
    apply ih
    intro t ht hc
    apply h t (fun _ hx => (ht hx).1)
    intro x hx y hy r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact (ht hx).2.trans (ht hy).2.symm
    exact hc x hx y hy r hr'

theorem Fixed.solves {qs : List Q} (h : Fixed read target s qs) :
    Solves read target qs.length s := by
  rw [← zero_add qs.length]
  exact scheduled qs fun _ ht hc => .done fun x hx y hy =>
    h x (ht hx) y (ht hy) (hc x hx y hy)

theorem Fixed.map {Q' : Type} {r : Q' → X → ℝ} {qs : List Q}
    (h : Fixed read target s qs) (f : Q → Q')
    (sim : ∀ q ∈ qs, ∀ x ∈ s, ∀ y ∈ s, r (f q) x = r (f q) y → read q x = read q y) :
    Fixed r target s (qs.map f) := by
  intro x hx y hy hr
  exact h x hx y hy fun q hq => sim q hq x hx y hy
    (hr _ (List.mem_map_of_mem hq))

theorem Solves.follow (h : Solves read target n s) {z : X → Z}
    (extra : ∀ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, target x = target y) → Solves read z m t) :
    Solves read z (m + n) s := by
  induction h with
  | done same => exact extra _ Subset.rfl same
  | ask q _ ih =>
    rw [← Nat.add_assoc]
    exact .ask q fun a => ih a fun t ht => extra t (fun _ hx => (ht hx).1)

def schedule {ι : Type} [Fintype ι] (f : ι → Q) : List Q := Finset.univ.toList.map f

@[simp] theorem schedule_length {ι : Type} [Fintype ι] (f : ι → Q) :
    (schedule f).length = Fintype.card ι := by simp [schedule]

theorem in_schedule {ι : Type} [Fintype ι] (f : ι → Q) (i : ι) : f i ∈ schedule f :=
  List.mem_map.mpr ⟨i, by simp, rfl⟩

end SymplecticTomography

