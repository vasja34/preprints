module

public import FourChannels.Models

@[expose] public section
noncomputable section

/-! Combinatorial classification. This part takes values in propositions.
Rounding will supply the hypotheses for both exact and approximate tests. -/

namespace FourChannels
open Kind Quad
variable {D : Type}

def shape : Kind → Quad D → Prop
  | identity => fun x => x.a = x.i ∧ x.b = x.j
  | dephase => fun x => x.a = x.i ∧ x.b = x.j ∧ x.i = x.j
  | mixed => fun x => x.a = x.b ∧ x.i = x.j
  | uniform => fun x => x.i = x.j

def Apart (x : Quad D) : Prop := x.a ≠ x.b ∧ x.a ≠ x.i ∧ x.a ≠ x.j ∧
  x.b ≠ x.i ∧ x.b ≠ x.j ∧ x.i ≠ x.j

theorem Apart.same {x y : Quad D} (h : Apart x) (k : Apart y) : Same x y := by
  unfold Apart at *
  unfold Same
  grind

def PairRule (P : Quad D → Prop) : Prop :=
  ∀ x y u v, Same (x.zip y) (u.zip v) → (P x ∧ P y ↔ P u ∧ P v)

structure SupportRule (P : Quad D → Prop) : Prop where
  base : ∀ z, P (.const z)
  pairs : PairRule P
  trace : ∀ a i j, i ≠ j → ¬ P ⟨a,a,i,j⟩
  corners : ∀ a b i j, P ⟨a,b,i,j⟩ → P (.diag a i) ∧ P (.diag b j)
  separate : ∀ x y, Apart (x.zip y) → ¬ (P x ∧ P y)

namespace SupportRule
variable {P : Quad D → Prop} (h : SupportRule P)
include h

theorem coalesce {x y : Quad D} (he : Same x y) : P x ↔ P y := by
  have e := h.pairs x x y y (by simpa [Same, zip] using he)
  simpa using e

theorem rigid {z w : D} (hne : z ≠ w) (hu : ¬ P (.diag z w)) :
    ∃ e, (e = identity ∨ e = dephase) ∧ ∀ x, P x ↔ shape e x := by
  have diag_only {a b : D} (e : P (.diag a b)) : a = b := by
    by_contra hab
    exact hu ((h.coalesce (x := .diag a b) (y := .diag z w)
      (by simp [Same, diag, hab, hne])).mp e)
  have only {a b i j : D} (e : P ⟨a,b,i,j⟩) : a = i ∧ b = j :=
    ⟨diag_only (h.corners a b i j e).1,diag_only (h.corners a b i j e).2⟩
  have off {a b : D} (hab : a ≠ b) : P ⟨a,b,a,b⟩ ↔ P ⟨z,w,z,w⟩ :=
    h.coalesce (by simp [Same, hab, hne, Ne.symm hab, Ne.symm hne])
  by_cases hv : P ⟨z,w,z,w⟩
  · refine ⟨identity,Or.inl rfl,?_⟩
    rintro ⟨a,b,i,j⟩
    simp only [shape]
    refine ⟨only,?_⟩
    rintro ⟨rfl,rfl⟩
    by_cases hab : a = b
    · subst b; exact h.base a
    · exact (off hab).mpr hv
  · refine ⟨dephase,Or.inr rfl,?_⟩
    rintro ⟨a,b,i,j⟩
    simp only [shape]
    constructor
    · intro e
      obtain ⟨rfl,rfl⟩ := only e
      exact ⟨rfl,rfl,by by_contra hab; exact hv ((off hab).mp e)⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact h.base _

theorem reset {z w : D} (hne : z ≠ w) (hu : P (.diag z w)) :
    ∃ e, (e = mixed ∨ e = uniform) ∧ ∀ x, P x ↔ shape e x := by
  have all_diag (a i : D) : P (.diag a i) := by
    by_cases ha : a = i
    · subst i; exact h.base a
    · exact (h.coalesce (y := .diag z w) (by simp [Same, diag, ha, hne])).mpr hu
  have only {a b i j : D} (e : P ⟨a,b,i,j⟩) : i = j := by
    by_contra hij
    by_cases hab : a = b
    · subst b; exact h.trace a i j hij e
    apply h.separate ⟨a,b,i,j⟩ (.diag z w) _ ⟨e,hu⟩
    simp [Apart, zip, diag, hab, hij, hne]
  have off {a b i : D} (hab : a ≠ b) : P ⟨a,b,i,i⟩ ↔ P ⟨z,w,z,z⟩ := by
    have e := h.pairs ⟨a,b,i,i⟩ (.diag z w) ⟨z,w,z,z⟩ (.diag z w)
      (by simp [Same, zip, diag, hab, hne])
    simpa only [and_iff_left hu] using e
  by_cases hv : P ⟨z,w,z,z⟩
  · refine ⟨uniform,Or.inr rfl,?_⟩
    rintro ⟨a,b,i,j⟩
    simp only [shape]
    refine ⟨only,?_⟩
    rintro rfl
    by_cases hab : a = b
    · subst b; exact all_diag a i
    · exact (off hab).mpr hv
  · refine ⟨mixed,Or.inl rfl,?_⟩
    rintro ⟨a,b,i,j⟩
    simp only [shape]
    constructor
    · intro e
      obtain rfl := only e
      exact ⟨by by_contra hab; exact hv ((off hab).mp e),rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact all_diag _ _

theorem classify {z w : D} (hne : z ≠ w) : ∃ e, ∀ x, P x ↔ shape e x := by
  by_cases hu : P (.diag z w)
  · obtain ⟨e,_,f⟩ := h.reset hne hu
    exact ⟨e,f⟩
  · obtain ⟨e,_,f⟩ := h.rigid hne hu
    exact ⟨e,f⟩

end SupportRule
end FourChannels
