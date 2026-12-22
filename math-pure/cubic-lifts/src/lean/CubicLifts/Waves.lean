module

public import CubicLifts.Residues

/-! Local contributions to the harmonic. Moving a contact height rotates
its nonzero contribution by exactly the same phase, at either parity of
the depth. -/

@[expose] public section
namespace CubicLifts
open Finset
noncomputable section
variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

def wave (c d : Level p k × Level p k) (P : ZMod p × ZMod p) :=
  amplitude (fun t => ((part (reduce p k) c d t P).card : ℤ))

theorem sum_waves (c d : Level p k × Level p k) :
    harmonic c d = ∑ P, wave c d P := by
  rw [harmonic_profile]
  simp only [wave,amplitude,split_profile (reduce p k), Nat.cast_sum, Int.cast_sum, Finset.sum_mul]
  exact sum_comm

theorem simple_zero (c d : Level p k × Level p k) (P : ZMod p × ZMod p)
    (h : ¬contact (pairMap (reduce p k) c) (pairMap (reduce p k) d) P) : wave c d P = 0 := by
  apply invariant_vanishes (stride_ne p k)
  intro t
  by_cases hj : jet (pairMap (reduce p k) c) (pairMap (reduce p k) d) P = 0
  · have empty (w) : part (reduce p k) c d w P = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ hx => h ⟨(part_reduces hx).1,hj⟩)
    rw [empty,empty]
  · rw [part_simple (level_map p k) hj,part_simple (level_map p k) hj,map_add,
      reduce_stride,add_zero]

namespace Mark
variable (U : Mark k a)
def contribution (c : Lifts k a) := wave c.val U.d U.P

theorem localized (c : Lifts k a) : Localized k U.base (U.contribution c) := by
  refine ⟨fun t => (part (reduce p k) c.val U.d t U.P).card,rfl,fun t ht => ?_⟩
  have he : part (reduce p k) c.val U.d t U.P = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hx => ht (part_reduces hx).2.symm)
  simp [he]

theorem nonzero (c : Lifts k a) : U.contribution c ≠ 0 := by
  intro h
  let t := phase U.d (U.point c)
  have hz := zero_shift (fun w => (part (reduce p k) c.val U.d w U.P).card) h t
  have he (w : Level p k) := part_parity (level_map p k) w (two_ne U.hp)
    (by rw [c.property];exact U.hs) U.hd (by rw [c.property];exact U.ho) (U.point_spec c)
  have hne : t ≠ t+stride p k := fun e => stride_ne p k (add_eq_left.mp e.symm)
  have eq : ((part (reduce p k) c.val U.d (t+stride p k) U.P).card : ZMod 2) =
      ((part (reduce p k) c.val U.d t U.P).card : ZMod 2) := by
    exact congrArg (Nat.cast : ℕ → ZMod 2) (Nat.cast_injective (R := ℤ) hz)
  rw [he,he,ite_eq_right hne,ite_eq_left (show phase U.d (U.point c) = t by rfl)] at eq
  exact zero_ne_one eq

theorem rotation (c c' : Lifts k a) :
    U.contribution c' = U.contribution c *
      ZMod.stdAddChar ((U.height c').val-(U.height c).val) := by
  apply translated_amplitude
  intro t
  have he : reduce p k (t+((U.height c').val-(U.height c).val)) = reduce p k t := by
    rw [map_add,map_sub,(U.height c').property,(U.height c).property,sub_self,add_zero]
  by_cases ht : reduce p k t = U.base
  · obtain ⟨u,_,hn⟩ := U.normal_profile
    rw [hn c' _ (he.trans ht),hn c _ ht,
      show t+((U.height c').val-(U.height c).val)-(U.height c').val = t-(U.height c).val by ring]
  · have empty (b : Lifts k a) (w) (h : reduce p k w ≠ U.base) :
        part (reduce p k) b.val U.d w U.P = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun _ hx => h (part_reduces hx).2.symm)
    rw [empty c' _ (he ▸ ht),empty c t ht]

end Mark

structure PairOnly (U V : Mark k a) : Prop where
  same : V.d = U.d
  diff : U.P.1 ≠ V.P.1
  only : ∀ P, contact a (pairMap (reduce p k) U.d) P → P = U.P ∨ P = V.P

theorem PairOnly.split {U V : Mark k a} (h : PairOnly U V) (c : Lifts k a) :
    harmonic c.val U.d = U.contribution c + V.contribution c := by
  have ne : V.P ≠ U.P := fun e => h.diff (congrArg Prod.fst e.symm)
  rw [sum_waves,← sum_erase_add _ _ (mem_univ U.P),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨ne,mem_univ V.P⟩)]
  have he : ∑ P ∈ (univ.erase U.P).erase V.P, wave c.val U.d P = 0 := by
    apply sum_eq_zero
    intro P hP
    obtain ⟨hv,ht⟩ := mem_erase.mp hP
    apply simple_zero
    rw [c.property]
    exact fun hh => (h.only P hh).elim (mem_erase.mp ht).1 hv
  rw [he,zero_add,add_comm,Mark.contribution,Mark.contribution,h.same]

end
end CubicLifts
