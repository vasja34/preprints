module

public import FourChannels.Thin

@[expose] public section
noncomputable section

namespace FourChannels
open Kind Quad

variable {D : Type} {T : Table D} {z w : D}

variable [Fintype D] [DecidableEq D]

def parityTable (D : Type) [Fintype D] [DecidableEq D] : Table D :=
  fun x => if x.a = x.b ↔ x.i = x.j then (Fintype.card D : ℂ)⁻¹ else 0

namespace Flat
variable (h : Flat T z) (ht : TP T) (hn : z ≠ w) (hu : active T (.diag z w))
include h hn hu

omit [Fintype D] in
theorem full_diag (a i : D) : active T (.diag a i) := by
  by_cases e : a = i
  · subst i; exact h.equal_letter a
  exact (h.diagonal_contrast hn e).mpr hu

include ht

theorem wide_scale : T (.const z) = (Fintype.card D : ℂ)⁻¹ := by
  have e := ht z z
  have f (a : D) : T ⟨a,a,z,z⟩ = T (.const z) := h.value (h.full_diag hn hu a z)
  simp [f] at e
  exact eq_inv_of_mul_eq_one_right e

theorem wide_iff (x : Quad D) :
    active T x ↔
      (x.a = x.b ∧ x.i = x.j) ∨
      (active T (leftWing z w) ∧ x.a ≠ x.b ∧ x.i = x.j) ∨
      (active T (straight z w) ∧ x.a ≠ x.b ∧ x.i ≠ x.j) := by
  obtain ⟨a,b,i,j⟩ := x
  by_cases hab : a = b
  · subst b
    by_cases hij : i = j
    · subst j; exact iff_of_true (h.full_diag hn hu a i) (.inl ⟨rfl,rfl⟩)
    simpa [hij] using h.off_trace ht a i j hij
  have rel (v : Quad D) (e : Same ((Quad.mk a b i j).zip (.diag z w)) (v.zip (.diag z w))) :
      active T ⟨a,b,i,j⟩ ↔ active T v := by simpa [hu] using h.pairs _ _ _ _ e
  by_cases hij : i = j
  · simp only [hab,hij,not_false_eq_true,ne_eq,not_true_eq_false,and_false,
      and_true,false_or,or_false]
    simpa [hij] using rel (leftWing z w) (by simp [Same,zip,diag,leftWing,hn,hab,hij])
  simp only [hab,hij,not_false_eq_true,ne_eq,and_false,and_true,false_or]
  exact rel (straight z w) (by simp [Same,zip,diag,straight,hn,hab,hij])

theorem wide : T = standard D mixed ∨ T = standard D uniform ∨
    (T = parityTable D ∧ ¬ NoFour T) := by
  classical
  have e (x : Quad D) :
      T x = if active T x then (Fintype.card D : ℂ)⁻¹ else 0 := by
    split
    · exact (h.value ‹_›).trans (h.wide_scale ht hn hu)
    · exact not_not.mp ‹_›
  have v := h.wide_iff ht hn hu
  by_cases a : active T (straight z w)
  · have b : ¬ active T (leftWing z w) := by
      intro hl
      have eq : Same ((straight z w).zip (leftWing z w))
          ((Quad.mk z z z w).zip (leftWing z w)) := by
        simp [Same,zip,straight,leftWing,hn,Ne.symm hn]
      exact h.off_trace ht z z w hn ((h.pairs _ _ _ _ eq).mp ⟨a,hl⟩).1
    right; right
    refine ⟨?_,fun f => f _ _ ?_ ⟨a,hu⟩⟩
    · funext x
      rw [e]
      have ha : active T x ↔ (x.a = x.b ↔ x.i = x.j) := by rw [v]; grind
      simp [ha,parityTable]
    · simp [Apart,straight,diag,zip,hn,Ne.symm hn]
  by_cases b : active T (leftWing z w)
  · right; left
    funext x
    rw [e]
    have ha : active T x ↔ x.i = x.j := by rw [v]; grind
    simp [ha,standard]
  left
  funext x
  rw [e]
  have ha : active T x ↔ x.a = x.b ∧ x.i = x.j := by rw [v]; grind
  simp [ha,standard]

end Flat

theorem parity_coin : parityTable Bit = coin := by
  have eq : ∀ a b i j : Bit, ((a = b ↔ i = j) ↔ (a = i ↔ b = j)) := by decide
  funext x
  rw [coin_formula]
  simp [parityTable,Bit,balanced,eq,one_div]

end FourChannels
