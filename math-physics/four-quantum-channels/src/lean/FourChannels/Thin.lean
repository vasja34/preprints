module

public import FourChannels.Exact

@[expose] public section
noncomputable section

namespace FourChannels
open Kind Quad

variable {D : Type} {T : Table D} {z w : D}

def straight (z w : D) : Quad D := ⟨z,w,z,w⟩
def crossed (z w : D) : Quad D := ⟨z,w,w,z⟩
def leftWing (z w : D) : Quad D := ⟨z,w,z,z⟩
def rightWing (z w : D) : Quad D := ⟨z,w,w,w⟩

def copyRow (D : Type) [DecidableEq D] : Table D :=
  fun x => if x.a = x.i ∧ x.i = x.j then 1 else 0
def copyCol (D : Type) [DecidableEq D] : Table D :=
  fun x => if x.b = x.i ∧ x.i = x.j then 1 else 0

variable [Fintype D] [DecidableEq D]

def Thin (T : Table D) : Prop :=
  T = standard D dephase ∨ T = standard D identity ∨ T = transposeTable D ∨
  T = copyRow D ∨ T = copyCol D

namespace Flat

variable (h : Flat T z) (ht : TP T) (hn : z ≠ w) (hu : ¬ active T (.diag z w))
include h ht hn hu

theorem thin_scale : T (.const z) = 1 := by
  have f (a : D) : T ⟨a,a,z,z⟩ = if a = z then T (.const z) else 0 := by
    split
    · subst a; rfl
    · exact not_not.mp (mt (h.diagonal_contrast hn ‹_›).mp hu)
  have e := ht z z
  simpa [f] using e

theorem exclusive :
    (active T (straight z w) →
      ¬active T (crossed z w) ∧ ¬active T (leftWing z w) ∧ ¬active T (rightWing z w)) ∧
    (active T (crossed z w) → ¬active T (leftWing z w) ∧ ¬active T (rightWing z w)) ∧
    (active T (leftWing z w) → ¬active T (rightWing z w)) := by
  have forbid (x y v : Quad D) (hx : active T x)
      (hv : ¬active T v) (e : Same (x.zip y) (x.zip v)) : ¬ active T y :=
    fun hy => hv ((h.pairs _ _ _ _ e).mp ⟨hx,hy⟩).2
  have p := h.off_trace ht z z w hn
  have q := h.off_trace ht z w z (Ne.symm hn)
  refine ⟨fun a => ⟨forbid _ _ _ a hu ?_,forbid _ _ _ a p ?_,forbid _ _ _ a q ?_⟩,
    fun b => ⟨forbid _ _ _ b q ?_,forbid _ _ _ b p ?_⟩,fun c => forbid _ _ _ c hu ?_⟩
  all_goals simp [Same,zip,diag,straight,crossed,leftWing,rightWing,hn,Ne.symm hn]

/-- A surviving letter with unequal inputs must place both of them in the output.
A surviving letter with equal inputs must retain at least one occurrence. -/
theorem thin_iff (x : Quad D) :
    active T x ↔
      (x.a = x.i ∧ x.b = x.j ∧ x.i = x.j) ∨
      (active T (straight z w) ∧ x.a = x.i ∧ x.b = x.j) ∨
      (active T (crossed z w) ∧ x.a = x.j ∧ x.b = x.i) ∨
      (active T (leftWing z w) ∧ x.a = x.i ∧ x.i = x.j) ∨
      (active T (rightWing z w) ∧ x.b = x.i ∧ x.i = x.j) := by
  constructor
  · intro hx
    obtain ⟨a,b,i,j⟩ := x
    simp only
    by_cases he : a = b
    · subst b
      have e : i = j := by by_contra f; exact h.off_trace ht a i j f hx
      subst j
      have e : a = i := by by_contra f; exact hu ((h.diagonal_contrast hn f).mp hx)
      exact .inl ⟨e,e,rfl⟩
    by_cases e : i = j
    · subst j
      have v : a = i ∨ b = i := by
        by_contra! f
        exact hu (h.coarser hx (by simp [Same,zip,diag,he,f]))
      rcases v with rfl | rfl
      · right; right; right; left
        exact ⟨h.coarser hx (by simp [Same,zip,leftWing,he,Ne.symm he]),rfl,rfl⟩
      · right; right; right; right
        exact ⟨h.coarser hx (by simp [Same,zip,rightWing,he]),rfl,rfl⟩
    have h₁ : a = i ∨ b = i := by
      by_contra! f
      exact h.off_trace ht z w z (Ne.symm hn)
        (h.coarser hx (by simp [Same,zip,he,e,f]))
    have h₂ : a = j ∨ b = j := by
      by_contra! f
      exact h.off_trace ht z z w hn (h.coarser hx (by simp [Same,zip,he,e,f]))
    rcases (show a = i ∧ b = j ∨ a = j ∧ b = i by grind) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · right; left
      exact ⟨h.coarser hx (by simp [Same,zip,straight,he,Ne.symm he]),rfl,rfl⟩
    · right; right; left
      exact ⟨h.coarser hx (by simp [Same,zip,crossed,he,e]),rfl,rfl⟩
  · rintro (⟨ha,hb,hi⟩ | ⟨a,ha,hb⟩ | ⟨a,ha,hb⟩ | ⟨a,ha,hb⟩ | ⟨a,ha,hb⟩)
    · exact h.coarser (h.equal_letter z) (by simp [Same,zip,Quad.const,diag,ha,hb,hi])
    all_goals
      apply h.coarser a
      simp [Same,zip,straight,crossed,leftWing,rightWing,hn,Ne.symm hn,ha,hb]

theorem thin : Thin T := by
  have v := h.thin_iff ht hn hu
  have e := h.exclusive ht hn hu
  have one := h.thin_scale ht hn hu
  have f (x : Quad D) : T x = 0 ∨ T x = 1 := by simpa [one] using h.binary x
  have ext (U : Table D) (hs : ∀ x, active T x ↔ U x = 1) (hb : ∀ x, U x = 0 ∨ U x = 1) :
      T = U := by
    funext x
    have a := hs x
    unfold active at a
    rcases f x with t | t <;> rcases hb x with b | b <;> simp [t,b] at a ⊢
  rcases e with ⟨f₁,f₂,f₃⟩
  by_cases a : active T (straight z w)
  · right; left
    obtain ⟨b,c,d⟩ := f₁ a
    apply ext
    · intro x; rw [v]; simp [a,b,c,d,standard]; grind
    · intro x; simp only [standard]; split <;> simp
  by_cases b : active T (crossed z w)
  · right; right; left
    obtain ⟨c,d⟩ := f₂ b
    apply ext
    · intro x; rw [v]; simp [a,b,c,d,transposeTable]; grind
    · intro x; simp only [transposeTable]; split <;> simp
  by_cases c : active T (leftWing z w)
  · right; right; right; left
    have d := f₃ c
    apply ext
    · intro x; rw [v]; simp [a,b,c,d,copyRow]; grind
    · intro x; simp only [copyRow]; split <;> simp
  by_cases d : active T (rightWing z w)
  · right; right; right; right
    apply ext
    · intro x; rw [v]; simp [a,b,c,d,copyCol]; grind
    · intro x; simp only [copyCol]; split <;> simp
  left
  apply ext
  · intro x; rw [v]; simp [a,b,c,d,standard]
  · intro x; simp only [standard]; split <;> simp

end Flat
end FourChannels
