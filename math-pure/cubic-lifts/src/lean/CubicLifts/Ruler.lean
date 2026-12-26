module

public import CubicLifts.Precision

/-! Public calibration. Half-sums and half-differences separate the
orientation from a signed real position on a common ruler. -/
@[expose] public section
namespace CubicLifts
open ComplexConjugate
noncomputable section
variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

abbrev Shift (p k : ℕ) [Fact p.Prime] := Above k (0 : ZMod p)

namespace Ruler

def turn (w : ℂ) (s : Shift p k) := w * ZMod.stdAddChar s.val
def tick (u w : ℂ) (t : Shift p k) := 2 * (u / w * ZMod.stdAddChar t.val).re

theorem root (u v : ℂ) : ∃ w : ℂ, w^2 = u*v :=
  IsAlgClosed.exists_pow_nat_eq (u*v) (by norm_num)

theorem calibrate {u v w : ℂ} (hu : u ≠ 0) (he : ‖u‖ = ‖v‖)
    (hw : w^2 = u*v) :
    ‖w‖ = ‖u‖ ∧ ‖u/w‖ = 1 ∧ v = w * conj (u/w) := by
  have hn : ‖w‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← norm_pow,hw,norm_mul,← he,sq]
  have h0 := norm_ne_zero_iff.mpr hu
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hn ▸ h0)
  have hd : ‖u/w‖ = 1 := by rw [norm_div,hn,div_self h0]
  refine ⟨hn,hd,?_⟩
  have hc := product_norm (u/w)
  rw [hd,Complex.ofReal_one,one_pow] at hc
  apply mul_left_cancel₀ hu
  calc
    _ = w^2 * ((u/w)*conj (u/w)) := by rw [hc,mul_one,hw]
    _ = _ := by field_simp

theorem tick_bound {u w : ℂ} (hn : ‖u/w‖ = 1) (t : Shift p k) :
    |tick u w t| ≤ 2 := by
  rw [tick,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := Complex.abs_re_le_norm (u / w * ZMod.stdAddChar t.val)
  rw [norm_mul,hn,char_norm,one_mul] at h
  linarith

theorem factor {u v w : ℂ} (hw : w ≠ 0) (hv : v = w * conj (u/w))
    (s t : Shift p k) :
    u * ZMod.stdAddChar (s.val+t.val) + v * ZMod.stdAddChar (s.val-t.val) =
      (tick u w t : ℂ) * turn w s := by
  rw [tick,← Complex.add_conj,turn,hv,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,map_mul]
  field_simp

def positions {r b : ZMod p} (x : Above k r) (y : Above k b)
    (i : Shift p k × Shift p k) : Above k r × Above k b :=
  (⟨x.val+(i.1.val+i.2.val), by rw [map_add,map_add,x.property,i.1.property,i.2.property]; simp⟩,
   ⟨y.val+(i.1.val-i.2.val), by rw [map_add,map_sub,y.property,i.1.property,i.2.property]; simp⟩)

theorem coordinates {r b : ZMod p} (hp : 5 ≤ p) (x : Above k r) (y : Above k b) :
    Function.Bijective (positions x y) := by
  have hu : IsUnit (2 : Level p k) :=
    (level_map p k).unit (by rw [map_ofNat]; exact two_ne hp)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp only [Fintype.card_prod,Shift,above_card]⟩
  rintro ⟨s,t⟩ ⟨s',t'⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have f := congrArg Subtype.val h₁
  have g := congrArg Subtype.val h₂
  dsimp only at f g
  apply Prod.ext
  · apply Subtype.ext
    apply hu.mul_left_cancel
    dsimp only
    linear_combination f+g
  · apply Subtype.ext
    apply hu.mul_left_cancel
    dsimp only
    linear_combination f-g

end Ruler

namespace PairOnly
open Ruler
variable {U V : Mark k a} (H : PairOnly U V)

def grid (c₀ : Lifts k a) (i : Shift p k × Shift p k) :=
  (Equiv.ofBijective _ (U.independent V H.diff)).symm
    (positions (U.height c₀) (V.height c₀) i)

theorem grid_bijective (c₀ : Lifts k a) : Function.Bijective (H.grid c₀) :=
  (Equiv.ofBijective _ (U.independent V H.diff)).symm.bijective.comp
    (Ruler.coordinates U.hp (U.height c₀) (V.height c₀))

theorem ruler (c₀ : Lifts k a) (w : ℂ) (hw : w^2 = U.contribution c₀ * V.contribution c₀) :
    ‖w‖ = Real.sqrt ↑(p^(k+2) : ℕ) ∧
    (∀ t : Shift p k, |tick (U.contribution c₀) w t| ≤ 2) ∧
    ∀ s t : Shift p k, harmonic (H.grid c₀ (s,t)).val U.d =
      (tick (U.contribution c₀) w t : ℂ) * turn w s := by
  have same (M : Mark k a) : ‖M.contribution c₀‖ = Real.sqrt ↑(p^(k+2) : ℕ) := by
    obtain ⟨u,hu,h⟩ := M.signed_phase
    rw [h,norm_mul,quadratic_norm p k M.hp]
    change _ * ‖Spacing.point u (M.height c₀).val‖ = _
    rw [Spacing.point_norm hu,mul_one]
  obtain ⟨hn,hd,hv⟩ := calibrate (U.nonzero c₀) ((same U).trans (same V).symm) hw
  refine ⟨hn.trans (same U), tick_bound hd, ?_⟩
  intro s t
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact norm_ne_zero_iff.mpr (U.nonzero c₀))
  have eq : (U.height (H.grid c₀ (s,t)),V.height (H.grid c₀ (s,t))) =
      positions (U.height c₀) (V.height c₀) (s,t) :=
    (Equiv.ofBijective _ (U.independent V H.diff)).apply_symm_apply _
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
  rw [H.split,U.rotation c₀,V.rotation c₀,h₁,h₂]
  dsimp only [positions]
  rw [add_sub_cancel_left,add_sub_cancel_left]
  exact factor hw0 hv s t

end PairOnly
end
end CubicLifts
