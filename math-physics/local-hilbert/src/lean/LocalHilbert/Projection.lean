module

public import LocalHilbert.Certificate
public import LocalHilbert.Families

/-! Controlling the original projections alone fails for a rotated direction. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Two
open Finset

def x : Vec 2 := ![1,0]
def y : Vec 2 := ![0,1]
def a : Form 2 := LinearMap.proj 0
def b : Form 2 := LinearMap.proj 1

def tests : List (Pair 2) := [(x,b),(y,a),(x+y,a+b)]

def turn : Mat 2 := dyad y a + dyad (x+y) b

theorem decompose (u : Vec 2) : u = u 0 • x + u 1 • y := by
  ext i
  fin_cases i <;> simp [x,y]

theorem dual (v : Form 2) : v = v x • a + v y • b := by
  apply LinearMap.ext
  intro u
  conv_lhs => rw [decompose u]
  rw [map_add,map_smul,map_smul]
  change u 0 * v x + u 1 * v y = v x * u 0 + v y * u 1
  ring

theorem counts {P : Mat 2} (h : rank P = 1) (ht : tr P = 1) : votes tests P = 1 := by
  have hc : ∀ i j k l : Bit,
      (k • a + l • b : Form 2) (i • x + j • y) = 1 →
        votes tests (dyad (i • x + j • y) (k • a + l • b)) = 1 := by decide +kernel
  obtain ⟨u,v,_,_,rfl⟩ := split_one h
  rw [tr_dyad] at ht
  have hw := decompose u
  have hv := dual v
  rw [hw,hv] at ht ⊢
  exact hc _ _ _ _ ht

theorem full : rank turn = 2 := by
  have he : ∀ i j : Bit, turn (i • x + j • y) = 0 → i • x + j • y = 0 := by decide +kernel
  have hk : LinearMap.ker turn = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u
    rw [decompose u]
    exact he _ _
  have hd := dimensions turn
  rw [hk,finrank_bot,add_zero] at hd
  exact hd

theorem rotated :
    ∃ f : Mat 2 → EuclideanSpace ℝ (Fin tests.length),
      (∀ B P, rank P = 1 → tr P = 1 → dist (f (B+P)) (f B)^2 = 1) ∧
      (∀ B, dist (f (B+turn)) (f B)^2 = 3) := by
  have hc : votes tests turn = 3 := by decide +kernel
  refine ⟨picture tests 1,fun B P h ht => ?_,fun B => ?_⟩
  · rw [picture_sq _ zero_lt_one,counts h ht,Nat.cast_one,div_one]
  · rw [picture_sq _ zero_lt_one,hc,div_one]
    norm_num

end LocalHilbert.Two
