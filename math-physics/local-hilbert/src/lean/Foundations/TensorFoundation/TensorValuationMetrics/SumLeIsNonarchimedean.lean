-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.GrindPerm
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace hPowIdentitySumsOverCutAndInteriorCoordinates
open Finset MulUnusedSectionVarsTheory


open Classical
noncomputable section
variable {D IsSymmSubCondition X : Type} [Fintype D] [Fintype IsSymmSubCondition]

abbrev FrameCondition (D IsSymmSubCondition : Type) := (Bool × D × D) ⊕ IsSymmSubCondition
abbrev TwoFamGenSymData (D IsSymmSubCondition : Type) := D × D × D × IsSymmSubCondition
abbrev IsLeftIsRight (D IsSymmSubCondition : Type) := {k : D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def toAffinePointSumLeIsNonarchimedean (g : TwoFamGenSymData D IsSymmSubCondition) : D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def expIdentitySumLeIsNonarchimedean (g : TwoFamGenSymData D IsSymmSubCondition) : D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma elim_subtype : (Sum.elim Subtype.val (Sum.elim toAffinePointSumLeIsNonarchimedean expIdentitySumLeIsNonarchimedean) :
    IsLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition → D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition).Bijective := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) (⟨a', ha'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩) h <;>
      simp [toAffinePointSumLeIsNonarchimedean, expIdentitySumLeIsNonarchimedean] at h ⊢ <;> grind
  · rintro ⟨k, ⟨_ | _, t, u⟩ | a, b | b⟩
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, k, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (k, t, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def equivPerm : Bool → FrameCondition D IsSymmSubCondition → FrameCondition D IsSymmSubCondition
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma rename_eq_f (b) (l : FrameCondition D IsSymmSubCondition) : equivPerm b (equivPerm b l) = l := by cases b <;> rcases l with ⟨s, t, u⟩ | _ <;> rfl
@[simp] lemma equiv_perm_sum_le_is_nonarchimedean (b) (l : IsSymmSubCondition) : equivPerm (D := D) b (.inr l) = .inr l := by cases b <;> rfl
def equivPermInvolutive (b b' : Bool) (k : IsLeftIsRight D IsSymmSubCondition) : IsLeftIsRight D IsSymmSubCondition := ⟨(k.1.1, equivPerm b k.1.2.1, equivPerm b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma involutive_gt (b : Bool) (b' : D → Bool) : Function.Involutive fun k : IsLeftIsRight D IsSymmSubCondition => equivPermInvolutive b (b' k.1.1) k :=
  fun k => by simp [equivPermInvolutive]
def degreeEqValuation (π : D → Equiv.Perm X) : FrameCondition D IsSymmSubCondition → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def existsCastSubmatrix (g : TwoFamGenSymData D IsSymmSubCondition) : Fin 4 → FrameCondition D IsSymmSubCondition := ![(toAffinePointSumLeIsNonarchimedean g).2.1, (expIdentitySumLeIsNonarchimedean g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def mvPolynomialIdentitySumLeIsNonarchimedean (π : D → Equiv.Perm X) (g : TwoFamGenSymData D IsSymmSubCondition) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def sumLeIsNonarchimedean (π : D → Equiv.Perm X) : IsLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (degreeEqValuation π k.1.2.2 * π k.1.1) (degreeEqValuation π k.1.2.1)) fun g b => π (cond b g.2.1 g.1)

end
end hPowIdentitySumsOverCutAndInteriorCoordinates
