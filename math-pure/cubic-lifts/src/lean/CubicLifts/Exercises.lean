module

public import CubicLifts.Occupied
public import CubicLifts.Horizontal
public import CubicLifts.Decode

/-! The complete and changed inputs, with their critical point and height
witnesses. The horizontal control loses the whole coefficient fibre. -/
@[expose] public section
namespace CubicLifts
open Finset

theorem graph_count {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    (c : R × R) (m t : R) :
    profile c (-m,1) t = #{x : R | x^3+c.1*x+c.2 = (m*x+t)^2} := by
  have eq (X : R × R) (h : X ∈ points c (-m,1) t) : X.2 = m*X.1+t := by
    have he : -m*X.1+1*X.2 = t := (mem_filter.mp h).2.2
    linear_combination he
  refine card_bij' (fun X _ => X.1) (fun x _ => (x,m*x+t)) ?_ ?_ ?_ (by intros;rfl)
  · intro X h
    exact mem_filter.mpr ⟨mem_univ _,by rw [← eq X h];exact sub_eq_zero.mp (mem_filter.mp h).2.1⟩
  · intro x h
    exact mem_filter.mpr ⟨mem_univ _,sub_eq_zero.mpr (mem_filter.mp h).2,
      by simp [phase]⟩
  · intro X h; exact Prod.ext rfl (eq X h).symm

theorem no_roots {p k : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {a : ZMod p × ZMod p}
    (hr : rootsOf a = ∅) (c : Lifts k a) : harmonic c.val (1,0) = 0 := by
  rw [sum_waves]
  apply sum_eq_zero
  intro P _
  apply simple_zero
  simp [c.property,show pairMap (reduce p k) (1,0) = (1,0) by simp [pairMap],
    horizontal_contact hp,hr]

namespace FortyOne
instance prime : Fact (Nat.Prime 41) := ⟨by decide +kernel⟩

def a : ZMod 41 × ZMod 41 := (1,1)
theorem smooth_a : smooth a := by unfold smooth a;decide +kernel

def U : Mark 0 a where
  d := (-13,1)
  P := (3,20)
  hp := by decide
  hs := smooth_a
  hd := Or.inr isUnit_one
  ho := by unfold ordinary contact;decide +kernel
def V : Mark 0 a where
  d := (-13,1)
  P := (6,31)
  hp := by decide
  hs := smooth_a
  hd := Or.inr isUnit_one
  ho := by unfold ordinary contact;decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem pair : PairOnly U V := by
  refine ⟨rfl,by decide,?_⟩
  simp only [Prod.forall,contact]
  decide +kernel

theorem initial : U.base = 22 ∧ V.base = 35 ∧ U.P.1 - V.P.1 = -3 ∧
    bend (pairMap (reduce 41 0) U.d) U.P = 4 ∧ bend (pairMap (reduce 41 0) V.d) V.P = 13 ∧
    slide (pairMap (reduce 41 0) U.d) U.P (-4) = (40,9) := by decide +kernel

def first : Lifts 0 a := ⟨(1,1),by decide +kernel⟩
def changed : Lifts 0 a := ⟨(42,83),by decide +kernel⟩

theorem heights :
    (U.height first).val = 350 ∧ (V.height first).val = 158 ∧
    (U.height changed).val = 145 ∧ (V.height changed).val = 814 := by
  rw [U.identify first (3,389) (by unfold contact;decide +kernel),
    V.identify first (949,728) (by unfold contact;decide +kernel),
    U.identify changed (1643,1332) (by unfold contact;decide +kernel),
    V.identify changed (375,646) (by unfold contact;decide +kernel)]
  decide +kernel

theorem readings :
    harmonic first.val U.d = 41*(ZMod.stdAddChar (350 : Level 41 0) + ZMod.stdAddChar (158 : Level 41 0)) ∧
    harmonic changed.val U.d = 41*(ZMod.stdAddChar (145 : Level 41 0) + ZMod.stdAddChar (814 : Level 41 0)) := by
  rw [pair.two first,pair.two changed,heights.1,heights.2.1,heights.2.2.1,heights.2.2.2]
  norm_num

theorem results :
    recover a 3 6 0 13 350 158 = first.val ∧
    recover a 3 6 0 13 145 814 = changed.val ∧
    readDigit (p := 41) (k := 0) (lineDisc first.val 13 145) = 9 ∧
    readDigit (p := 41) (k := 0) (lineDisc first.val 13 814) = 30 ∧
    correction (p := 41) (k := 0) first.val 13 145 3 = 5 ∧
    correction (p := 41) (k := 0) first.val 13 814 6 = 8 := by decide +kernel

theorem horizontal (c : Lifts 0 a) :
    harmonic c.val (1,0) = 0 ∧ Fintype.card (Survivors c) = 1681 := by
  have hr : rootsOf a = ∅ := by decide +kernel
  exact ⟨no_roots (by decide) hr c,by
    rw [horizontal_count (by decide) smooth_a c,hr];decide⟩

end FortyOne
end CubicLifts
