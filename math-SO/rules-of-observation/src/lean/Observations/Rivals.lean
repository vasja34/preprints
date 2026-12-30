import Observations.Fixed

/-! All eight maximal inadequate sets have explicit pairs of devices.
They can foil any decoder, including a decoder given repeated answers. -/
namespace Observations.Trials
open Signed Handle

def nameOf (x : Int) := showForm (readInt x)
def exampleAt (u w : Int) : Device := ⟨Term.a,nameOf u,Term.c,nameOf w⟩

def rivals (H : List Handle) :=
  ∃ s t, Legal s ∧ Legal t ∧ Law s ∧ ¬ Law t ∧ agrees H (query s) (query t)

variable {H : List Handle}

theorem inadequate (p : ¬Enough H) :
    (lp ∉ H ∧ mp ∉ H ∧ mm ∉ H) ∨
    (lm ∉ H ∧ mp ∉ H ∧ mm ∉ H) ∨
    (mp ∉ H ∧ mm ∉ H ∧ rp ∉ H) ∨
    (mp ∉ H ∧ mm ∉ H ∧ rm ∉ H) ∨
    (lm ∉ H ∧ rp ∉ H ∧ rm ∉ H) ∨
    (lp ∉ H ∧ rp ∉ H ∧ rm ∉ H) ∨
    (lp ∉ H ∧ lm ∉ H ∧ rm ∉ H) ∨
    (lp ∉ H ∧ lm ∉ H ∧ rp ∉ H) := by
  rw [Enough,count_outer,count_mid] at p
  by_cases a : lp ∈ H <;> by_cases b : lm ∈ H <;> by_cases c : rp ∈ H <;> by_cases d : rm ∈ H <;>
    simp [a,b,c,d] at p ⊢ <;> first | omega | by_cases i : mp ∈ H <;> by_cases j : mm ∈ H <;> simp_all

theorem realize (u w x y : Int) (K : List Handle)
    (a : Legal (exampleAt u w)) (b : Legal (exampleAt x y))
    (l : Aligned (exampleAt u w)) (r : ¬Aligned (exampleAt x y))
    (e : K.map (query (exampleAt u w)) = K.map (query (exampleAt x y)))
    (g : H ⊆ K) : rivals H :=
  ⟨_,_,a,b,sufficient_law l,fun n => r ((law_iff b).mp n),
    fun i f => fixed_match.mp e i (g f)⟩

theorem rivals_exist (p : ¬Enough H) : rivals H := by
  rcases inadequate p with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · apply realize 1 (-1) 5 3 [lm,rp,rm]
    · rw [sign_rules]; decide
    · rw [sign_rules]; decide
    · unfold Aligned; decide
    · unfold Aligned; decide
    · decide
    intro i f
    cases i <;> simp_all
  · apply realize (-1) 1 (-5) (-3) [lp,rp,rm]
    · rw [sign_rules]; decide
    · rw [sign_rules]; decide
    · unfold Aligned; decide
    · unfold Aligned; decide
    · decide
    intro i f
    cases i <;> simp_all
  · apply realize (-1) 1 3 5 [lp,lm,rm]
    · rw [sign_rules]; decide
    · rw [sign_rules]; decide
    · unfold Aligned; decide
    · unfold Aligned; decide
    · decide
    intro i f
    cases i <;> simp_all
  · apply realize 1 (-1) (-3) (-5) [lp,lm,rp]
    · rw [sign_rules]; decide
    · rw [sign_rules]; decide
    · unfold Aligned; decide
    · unfold Aligned; decide
    · decide
    intro i f
    cases i <;> simp_all
  · apply realize 1 (-1) 1 (-3) [mp,mm,lp]
    · rw [sign_rules]; decide
    · rw [sign_rules]; decide
    · unfold Aligned; decide
    · unfold Aligned; decide
    · decide
    intro i f
    cases i <;> simp_all
  · apply realize (-1) 1 (-1) 3 [mp,mm,lm]
    · rw [sign_rules]; decide
    · rw [sign_rules]; decide
    · unfold Aligned; decide
    · unfold Aligned; decide
    · decide
    intro i f
    cases i <;> simp_all
  · apply realize (-1) 1 (-3) 1 [mp,mm,rp]
    · rw [sign_rules]; decide
    · rw [sign_rules]; decide
    · unfold Aligned; decide
    · unfold Aligned; decide
    · decide
    intro i f
    cases i <;> simp_all
  · apply realize 1 (-1) 3 (-1) [mp,mm,rm]
    · rw [sign_rules]; decide
    · rw [sign_rules]; decide
    · unfold Aligned; decide
    · unfold Aligned; decide
    · decide
    intro i f
    cases i <;> simp_all

end Observations.Trials
