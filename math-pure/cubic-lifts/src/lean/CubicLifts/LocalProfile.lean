module

public import CubicLifts.NormalForm

/-! One translated square-count function describes the entire marked
residue class, uniformly over the coefficient fibre. -/

@[expose] public section
namespace CubicLifts
open Finset
variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

namespace Mark
variable (U : Mark k a)

def background : ℕ :=
  ∑ Q ∈ univ.erase U.P,
    if cubic a Q = 0 ∧ phase (pairMap (reduce p k) U.d) Q = U.base then 1 else 0

theorem background_count (c : Lifts k a) {t : Level p k} (ht : reduce p k t = U.base) :
    profile c.val U.d t = U.background + (part (reduce p k) c.val U.d t U.P).card := by
  rw [split_profile (reduce p k),← sum_erase_add _ _ (mem_univ U.P)]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro Q hQ
  by_cases hj : jet a (pairMap (reduce p k) U.d) Q = 0
  · have h : ¬(cubic a Q = 0 ∧ phase (pairMap (reduce p k) U.d) Q = U.base) :=
      fun hh => (mem_erase.mp hQ).1
        (unique_contact (prim_reduce _ U.hd) U.ho ⟨hh.1,hj⟩ hh.2.symm).symm
    rw [ite_eq_right h,card_eq_zero,eq_empty_iff_forall_notMem]
    intro X hx
    have he := part_reduces hx
    rw [c.property,ht] at he
    exact h he
  · rw [part_simple (level_map p k) (by rw [c.property]; exact hj),c.property,ht]

theorem normal_profile :
    ∃ u : Level p k, reduce p k u ≠ 0 ∧
      ∀ (c : Lifts k a) (t : Level p k), reduce p k t = U.base →
        (part (reduce p k) c.val U.d t U.P).card = squareCount (u*(t-(U.height c).val)) := by
  obtain ⟨L,hL⟩ := transversal U.hd
  have h := transverse_ne (two_ne U.hp) U.hs
    (show phase (pairMap (reduce p k) U.d) (pairMap (reduce p k) L) = 1 by
      rw [← map_phase,hL,map_one]) U.ho.1
  obtain ⟨u,hu⟩ := (level_map p k).onto
    (transverse a (pairMap (reduce p k) L) U.P 0 / bend (pairMap (reduce p k) U.d) U.P)
  refine ⟨u,by rw [hu]; exact div_ne_zero h U.ho.2,?_⟩
  intro c t ht
  have hδ : reduce p k (t-(U.height c).val) = 0 := by rw [map_sub,ht,(U.height c).property,sub_self]
  have h' := normal_count (level_map p k) (two_ne U.hp) (c := c.val)
    (by rw [c.property]; exact U.hs) U.hd hL (U.point_spec c).2
    (by rw [c.property,(U.point_spec c).1]; exact U.ho)
    (u := u) (by rw [c.property,(U.point_spec c).1]; exact hu) hδ
  rw [(U.point_spec c).1,show phase U.d (U.point c) = (U.height c).val by rfl,
    add_sub_cancel] at h'
  exact h'

theorem same_part {c c' : Lifts k a} (he : U.height c = U.height c')
    (t : Level p k) :
    (part (reduce p k) c.val U.d t U.P).card =
      (part (reduce p k) c'.val U.d t U.P).card := by
  by_cases ht : reduce p k t = U.base
  · obtain ⟨u,_,h⟩ := U.normal_profile
    rw [h c t ht, h c' t ht, he]
  · have h (b : Lifts k a) : part (reduce p k) b.val U.d t U.P = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ hx => ht (part_reduces hx).2.symm)
    rw [h c,h c']

end Mark
end CubicLifts
