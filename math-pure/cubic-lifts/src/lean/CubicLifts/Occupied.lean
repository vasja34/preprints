module

public import CubicLifts.Magnitude

/-! The line through a normalised ordinary contact has precisely one
other reduced point. Every lift of that point supplies one background
solution on every line in this residue class. -/
@[expose] public section
namespace CubicLifts
open Finset ComplexConjugate

variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

theorem Mark.one_other (U : Mark k a) (hv : U.d.2 = 1) : U.background = 1 := by
  let d := pairMap (reduce p k) U.d
  let z := -bend d U.P
  have hv' : d.2 = 1 := by simp [d,hv]
  have hd : primitive d := prim_reduce _ U.hd
  have hz : z ≠ 0 := neg_ne_zero.mpr U.ho.2
  have hw : slide d U.P z ≠ U.P :=
    fun e => hz (slide_inj hd _ (e.trans (slide_zero d U.P).symm))
  have ho : ordinary a d U.P := U.ho
  unfold background
  rw [sum_eq_single_of_mem (slide d U.P z) (mem_erase.mpr ⟨hw,mem_univ _⟩)]
  · change (if cubic a (slide d U.P z) = 0 ∧ phase d (slide d U.P z) = phase d U.P
        then 1 else 0) = (1:ℕ)
    rw [cubic_slide,ho.1.1,ho.1.2,phase_slide,hv']
    simp [z]
  · intro Q hQ hne
    apply ite_eq_right
    rintro ⟨hf,he⟩
    obtain ⟨w,rfl⟩ := phase_param hd he.symm
    have h : w ≠ 0 := fun hh => (mem_erase.mp hQ).1 (hh ▸ slide_zero d U.P)
    rw [cubic_slide,ho.1.1,ho.1.2,hv',one_pow,one_mul,zero_add,zero_add] at hf
    apply hne
    congr 1
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans
      ((mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left h)).resolve_left h))

theorem Mark.occupied (U : Mark 0 a) (c : Lifts 0 a) (hv : U.d.2 = 1)
    (t : Level p 0) (ht : reduce p 0 t = U.base) :
    profile c.val U.d t = 1 + if t = (U.height c).val then p else 0 := by
  rw [U.background_count c ht,U.one_other hv,U.missing_at_two c t ht]

theorem Mark.wave_two (U : Mark 0 a) (c : Lifts 0 a) :
    U.contribution c = (p : ℂ)*ZMod.stdAddChar (U.height c).val := by
  unfold contribution wave amplitude
  dsimp only
  rw [sum_eq_single_of_mem (U.height c).val (mem_univ _)]
  · rw [U.missing_at_two c _ (U.height c).property,ite_eq_left rfl]
    simp
  · intro t _ h
    by_cases ht : reduce p 0 t = U.base
    · rw [U.missing_at_two c t ht,ite_eq_right h];simp
    · have e : part (reduce p 0) c.val U.d t U.P = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun _ hx => ht (part_reduces hx).2.symm)
      simp [e]

theorem PairOnly.two {U V : Mark 0 a} (h : PairOnly U V) (c : Lifts 0 a) :
    harmonic c.val U.d =
      (p:ℂ)*(ZMod.stdAddChar (U.height c).val + ZMod.stdAddChar (V.height c).val) := by
  rw [h.split c,U.wave_two c,V.wave_two c,mul_add]

theorem Mark.identify (U : Mark k a) (c : Lifts k a) (X : Level p k × Level p k)
    (h : pairMap (reduce p k) X = U.P ∧ contact c.val U.d X) :
    (U.height c).val = phase U.d X :=
  congrArg (phase U.d) ((U.exists_unique c).unique (U.point_spec c) h)

/-- Each of the three real inputs uses a known reference. -/
theorem polarization (z : ℂ) :
    let w := ZMod.stdAddChar (1 : ZMod 3)
    (‖z+1‖ : ℂ)^2 + w*(‖z+w‖ : ℂ)^2 + w^2*(‖z+w^2‖ : ℂ)^2 = 3*z := by
  intro w
  have he : w^2+w+1 = 0 := by
    have hn : w ≠ 1 := (primitive_phase 3).ne_one (by decide)
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    have h : w ^ 3 = 1 := (primitive_phase 3).pow_eq_one
    linear_combination h
  have hw : conj w = w^2 := by
    rw [show w = _ from (rfl : w = ZMod.stdAddChar (1 : ZMod 3)),
      ← AddChar.map_neg_eq_conj,← AddChar.map_nsmul_eq_pow]
    congr 1
  rw [← product_norm,← product_norm,← product_norm,map_add,map_one,map_add,hw,map_add,map_pow,hw]
  ring_nf
  grind

end CubicLifts
