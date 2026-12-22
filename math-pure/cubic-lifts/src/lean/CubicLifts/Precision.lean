module

public import CubicLifts.Attainment

/-! Minimum distance in the specified complex embedding. -/
@[expose] public section
namespace CubicLifts
open Real Spacing
noncomputable section

variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p} {U V : Mark k a}

def separation (U V : Mark k a) : ℝ := √(↑(p^(k+2) : ℕ)) * gap k U.base V.base

namespace PairOnly
variable (h : PairOnly U V)
include h

theorem positive : 0 < separation U V := by
  obtain ⟨hm,hl,_⟩ := lengths k U.hp h.opposite
  have hp := U.hp
  exact mul_pos (by positivity) (mul_pos hm hl)

theorem least_distance :
    (∀ c c' : Lifts k a, c ≠ c' →
      separation U V ≤ ‖harmonic c.val U.d - harmonic c'.val U.d‖) ∧
    (∃ c c' : Lifts k a, c ≠ c' ∧
      ‖harmonic c.val U.d - harmonic c'.val U.d‖ = separation U V) := by
  obtain ⟨u,v,hu,hv,e⟩ := h.phases
  have bij := U.independent V h.diff
  have dist (c c' : Lifts k a) :
      ‖harmonic c.val U.d - harmonic c'.val U.d‖ =
      √(↑(p^(k+2) : ℕ))*‖pairSum u v (U.height c) (V.height c) -
                            pairSum u v (U.height c') (V.height c')‖ := by
    rw [e,e,← mul_sub,norm_mul,quadratic_norm p k U.hp]
    rfl
  constructor
  · intro c c' hn
    rw [dist,separation]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    exact pair_bound U.hp h.opposite hu hv (fun he => hn (bij.injective he))
  · obtain ⟨x,x',y,y',hne',he⟩ := pair_equal k U.hp h.opposite hu hv
    obtain ⟨c,hc⟩ := bij.surjective (x,y)
    obtain ⟨c',hc'⟩ := bij.surjective (x',y')
    refine ⟨c,c',fun h => hne' (hc.symm.trans (h ▸ hc')),?_⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hc
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj hc'
    rw [dist,h₁,h₂,h₃,h₄,he,separation]

theorem unique_near (z : ℂ) (c c' : Lifts k a)
    (hc : ‖harmonic c.val U.d-z‖ < separation U V / 2)
    (hc' : ‖harmonic c'.val U.d-z‖ < separation U V / 2) : c = c' := by
  by_contra he
  have hn := h.least_distance.1 c c' he
  have ht := norm_sub_le (harmonic c.val U.d-z) (harmonic c'.val U.d-z)
  rw [sub_sub_sub_cancel_right] at ht
  linarith

theorem tied_midpoint :
    ∃ (c c' : Lifts k a) (z : ℂ), c ≠ c' ∧
      ‖harmonic c.val U.d-z‖ = separation U V / 2 ∧
      ‖harmonic c'.val U.d-z‖ = separation U V / 2 := by
  obtain ⟨c,c',hne,he⟩ := h.least_distance.2
  let x := harmonic c.val U.d
  let y := harmonic c'.val U.d
  refine ⟨c,c',(x+y)/2,hne,?_⟩
  change ‖x-(x+y)/2‖ = _ ∧ ‖y-(x+y)/2‖ = _
  rw [show x-(x+y)/2 = (x-y)/2 by ring,show y-(x+y)/2 = -(x-y)/2 by ring,
    norm_div,norm_div,norm_neg,show ‖x-y‖ = _ from he]
  norm_num

end PairOnly
end
end CubicLifts
