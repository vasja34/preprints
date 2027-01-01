import Klein.Oct.Primitive
import Klein.Conjugates

/-!
Scott Hudson, arXiv:2607.20295, §7.2 and Conjecture 7.4.2.
The quantification here is restricted to the prime congruence classes
in that action. One counterexample to this restricted statement suffices.
-/
namespace Klein
open MulAction
open scoped MatrixGroups

def ExactFour (M Y : Type) [Group M] [MulAction M Y] : Prop :=
  RCLe M Y 4 ∧ ¬RCLe M Y 3

def Hudson742 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → 7 < p → (p % 8 = 3 ∨ p % 8 = 5) →
    ∀ J : Subgroup PGL(2,ZMod p), IsCoatom J → Nonempty (J ≃* Equiv.Perm (Fin 4)) →
      ExactFour PGL(2,ZMod p) (Conjugates J)

namespace Oct

theorem self_normalizing : Subgroup.normalizer (H : Set G) = H := by
  by_contra bad
  have top := maximal.2 _ (lt_of_le_of_ne Subgroup.le_normalizer (Ne.symm bad))
  have h : t ∈ Subgroup.normalizer (H : Set G) := top.symm ▸ Subgroup.mem_top t
  have a : el 1 ∈ H := ⟨1,rfl⟩
  have b := (Subgroup.mem_normalizer_iff''.mp h (el 1)).mp a
  have e := two_fixed _ ((fix_base _).mpr a) ((mem_base t _).mp b)
  exact (by decide : (1 : I) ≠ 0) (el_inj (e.trans el_zero.symm))

theorem conjugacy_bridge : ActionIso G X G (Conjugates H) :=
  Conjugates.coset_equivalent self_normalizing

theorem conjugate_exact : ExactThree G (Conjugates H) :=
  conjugacy_bridge.exact.mp exact_three

theorem full_statement :
    Nat.Prime 173 ∧ 7 < (173 : ℕ) ∧ 173 % 8 = 5 ∧
    Nat.card G = 5177544 ∧ Nat.card H = 24 ∧ IsCoatom H ∧
    Nonempty (H ≃* Equiv.Perm (Fin 4)) ∧
    Nat.card X = 215731 ∧ IsPreprimitive G X ∧ FaithfulSMul G X ∧ ExactThree G X ∧
    Nat.card (Conjugates H) = 215731 ∧ IsPreprimitive G (Conjugates H) ∧
    FaithfulSMul G (Conjugates H) ∧ ExactThree G (Conjugates H) := by
  let _ := primitive
  let _ := faithful
  have eq : Nat.card (Conjugates H) = Nat.card X := by
    obtain ⟨_,e,_⟩ := conjugacy_bridge
    exact Nat.card_congr e.symm
  exact ⟨by decide +kernel,by decide,by decide,card_group,card_H,maximal,⟨octahedral⟩,
    degree,primitive,faithful,exact_three,eq.trans degree,conjugacy_bridge.primitive,
    conjugacy_bridge.faithful,conjugate_exact⟩

end Oct

theorem not_hudson742 : ¬ Hudson742 := by
  intro all
  exact (all 173 (by decide +kernel) (by decide) (.inr (by decide))
    Oct.H Oct.maximal ⟨Oct.octahedral⟩).2 Oct.conjugate_exact.1

end Klein
