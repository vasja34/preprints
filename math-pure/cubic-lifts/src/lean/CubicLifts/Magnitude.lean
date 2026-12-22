module

public import CubicLifts.Waves

/-! The exact loss of phase when there are just two contacts. The
off-diagonal terms live in opposite, distinct residue classes. -/

@[expose] public section
namespace CubicLifts
open ComplexConjugate
variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

theorem product_norm (x : ℂ) : x*conj x = (‖x‖ : ℂ)^2 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

theorem separate_cross {r s : ZMod p} {x y z w : ℂ}
    (hn : r-s ≠ s-r) (hx : Localized k r x) (hy : Localized k s y)
    (hz : Localized k r z) (hw : Localized k s w)
    (h₁ : ‖x‖ = ‖z‖) (h₂ : ‖y‖ = ‖w‖) (he : ‖x+y‖ = ‖z+w‖) :
    x*conj y = z*conj w := by
  have h₃ : (x+y)*conj (x+y) = (z+w)*conj (z+w) := by rw [product_norm,he,product_norm]
  rw [map_add,map_add] at h₃
  have h₄ : x*conj x = z*conj z := by rw [product_norm,h₁,product_norm]
  have h₅ : y*conj y = w*conj w := by rw [product_norm,h₂,product_norm]
  have e : x*conj y-z*conj w = w*conj z-y*conj x := by linear_combination h₃ - h₄ - h₅
  have hh := (hw.cross hz).sub (hy.cross hx)
  rw [← e] at hh
  exact sub_eq_zero.mp (((hx.cross hy).sub (hz.cross hw)).disjoint hh hn)

theorem char_norm (x : Level p k) : ‖ZMod.stdAddChar x‖ = 1 := Circle.norm_coe _

theorem Mark.abs_fixed (U : Mark k a) (c c' : Lifts k a) :
    ‖U.contribution c‖ = ‖U.contribution c'‖ := by
  rw [U.rotation c c',norm_mul,char_norm,mul_one]

namespace PairOnly
variable {U V : Mark k a} (h : PairOnly U V)
include h

theorem opposite : U.base-V.base ≠ V.base-U.base := by
  have hv := V.ho.1
  rw [h.same] at hv
  have he : U.base ≠ V.base := by
    intro e
    rw [Mark.base,Mark.base,h.same] at e
    exact h.diff (congrArg Prod.fst (unique_contact (prim_reduce _ U.hd) U.ho hv e))
  intro hb
  apply he
  apply mul_left_cancel₀ (two_ne U.hp)
  linear_combination hb

theorem magnitude_iff (c c' : Lifts k a) :
    ‖harmonic c.val U.d‖ = ‖harmonic c'.val U.d‖ ↔
      (U.height c).val-(V.height c).val = (U.height c').val-(V.height c').val := by
  rw [h.split c,h.split c']
  constructor
  · intro he
    have e := separate_cross h.opposite (U.localized c) (V.localized c) (U.localized c')
      (V.localized c') (U.abs_fixed c c') (V.abs_fixed c c') he
    rw [U.rotation c c',V.rotation c c',map_mul,← AddChar.map_neg_eq_conj,
      mul_mul_mul_comm,← AddChar.map_add_eq_mul] at e
    have hh := mul_left_cancel₀ (mul_ne_zero (U.nonzero c)
      ((map_ne_zero (starRingEnd ℂ)).mpr (V.nonzero c))) ((mul_one _).trans e)
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p^(k+2)))] at hh
    have he' := ZMod.injective_stdAddChar hh
    linear_combination he'
  · intro he
    have e : (U.height c').val-(U.height c).val = (V.height c').val-(V.height c).val := by
      linear_combination -he
    rw [U.rotation c c',V.rotation c c',e,← add_mul,norm_mul,char_norm,mul_one]

theorem magnitude_count (c : Lifts k a) :
    Nat.card {z : Lifts k a // ‖harmonic z.val U.d‖ = ‖harmonic c.val U.d‖} = p^(k+1) := by
  let S := {z : Lifts k a // ‖harmonic z.val U.d‖ = ‖harmonic c.val U.d‖}
  let f : S → Above k U.base := fun z => U.height z.val
  have bij := U.independent V h.diff
  have inj : Function.Injective f := by
    intro x y he
    have e := (h.magnitude_iff x.val y.val).mp (x.property.trans y.property.symm)
    change U.height x.val = U.height y.val at he
    rw [he] at e
    exact Subtype.ext (bij.injective (Prod.ext he (Subtype.ext (sub_right_inj.mp e))))
  have sur : Function.Surjective f := by
    intro x
    let y : Above k V.base :=
      ⟨x.val-(U.height c).val+(V.height c).val,by
        rw [map_add,map_sub,x.property,(U.height c).property,(V.height c).property,sub_self,zero_add]⟩
    obtain ⟨z,hz⟩ := bij.surjective (x,y)
    have ex : U.height z = x := congrArg Prod.fst hz
    have ey : V.height z = y := congrArg Prod.snd hz
    have he := (h.magnitude_iff z c).mpr (by rw [ex,ey]; simp only [y]; ring)
    exact ⟨⟨z,he⟩,ex⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).trans
    (Nat.card_eq_fintype_card.trans (above_card k _))

end PairOnly
end CubicLifts
