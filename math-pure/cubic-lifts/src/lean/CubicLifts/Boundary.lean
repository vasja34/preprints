module

public import CubicLifts.Density
public import CubicLifts.Range

/-! A sharp uniform proportion. The denominator p counts all finite
slopes, including zero. Only nonzero ones contribute to the numerator. -/

@[expose] public section
namespace CubicLifts
open Finset

variable {p : ℕ} [Fact p.Prime] {c : ZMod p × ZMod p}

theorem density (hp : 41 ≤ p) (hs : smooth c) : 2*p ≤ 43*(useful c).card := by
  rcases lt_or_ge p 500 with h | h
  · exact Raw.finite_density hp h hs
  · exact tail_density h hs

theorem uniform_slope (hp : 41 ≤ p) (hs : smooth c) :
    ∃ m : ZMod p, m ≠ 0 ∧ 2 ≤ (abscissae c (-m,1)).card ∧
      ∀ (k : ℕ) (M : Level p k), reduce p k M = m →
        Function.Injective (fun z : Lifts k c => harmonic z.val (-M,1)) := by
  have h := density hp hs
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (useful c).card by omega)
  obtain ⟨hn,ht⟩ := (mem_filter.mp hm).2
  refine ⟨m,hn,ht,?_⟩
  intro k M e
  have hd : primitive (-M, (1 : Level p k)) := Or.inr isUnit_one
  apply (exact_criterion (by omega) hs hd).mpr
  simpa only [pairMap,map_one,map_neg,e] using ht

instance prime43 : Fact (Nat.Prime 43) := ⟨by decide +kernel⟩

def anchor43 (m : ZMod 43) : ZMod 43 :=
  (([0,35,10,0,17,0,14,23,0,0,15,27,33,0,0,0,3,8,0,39,24,41,41,24,39,
    0,8,3,0,0,0,33,27,15,0,0,23,14,0,17,0,10,35] : List ℕ)[m.val]?.getD 0 : ℕ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem single43 : ∀ m x : ZMod 43,
    slopeEquation (20,40) (-m,1) x = 0 → m = 15 ∨ m = 28 ∨ x = anchor43 m := by
  decide +kernel

theorem sharp_density :
    smooth ((20,40) : ZMod 43 × ZMod 43) ∧
      useful ((20,40) : ZMod 43 × ZMod 43) = {15,28} := by
  have hs : smooth ((20,40) : ZMod 43 × ZMod 43) := by unfold smooth; decide
  refine ⟨hs,eq_of_subset_of_card_le ?_ ?_⟩
  · intro m hm
    obtain ⟨_,hh⟩ := (mem_filter.mp hm).2
    obtain ⟨P,Q,hP,hQ,ne⟩ := (marks_iff _ _).mpr hh
    rw [mem_insert,mem_singleton]
    by_contra hx
    have u := single43 _ _ (slope_contact hP)
    have v := single43 _ _ (slope_contact hQ)
    have unique (x : ZMod 43) (h : m = 15 ∨ m = 28 ∨ x = anchor43 m) : x = anchor43 m :=
      (h.resolve_left (fun e => hx (Or.inl e))).resolve_left (fun e => hx (Or.inr e))
    exact ne ((unique _ u).trans (unique _ v).symm)
  · rw [card_insert_of_notMem (by decide),card_singleton]
    have := density (by decide) hs
    omega

end CubicLifts
