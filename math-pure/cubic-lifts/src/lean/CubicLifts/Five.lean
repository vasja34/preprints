module

public import CubicLifts.Exercises

/-! The omitted slot, odd depth and a failure of the two-wave conclusion
with four contacts. Each check is exact. -/
@[expose] public section
namespace CubicLifts.Five
open Finset

instance prime : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
def a : ZMod 5 × ZMod 5 := (1,1)

def U (k : ℕ) : Mark k a where
  d := (-1,1)
  P := (3,4)
  hp := by decide
  hs := by unfold smooth;decide
  hd := Or.inr isUnit_one
  ho := by simp only [pairMap,map_one,map_neg,ordinary,contact];decide
def V (k : ℕ) : Mark k a where
  d := (-1,1)
  P := (4,2)
  hp := by decide
  hs := by unfold smooth;decide
  hd := Or.inr isUnit_one
  ho := by simp only [pairMap,map_one,map_neg,ordinary,contact];decide

def lastCase : Lifts 0 a := ⟨(11,16),by decide +kernel⟩
def oddCase : Lifts 1 a := ⟨(31,61),by decide +kernel⟩

theorem marks :
    contact a (-1,1) (2,4) ∧ bend (-1,1) ((2,4) : ZMod 5 × ZMod 5) = 0 ∧
    (U 0).base = 1 ∧ (V 0).base = 3 ∧ (U 1).base = 1 ∧ (V 1).base = 3 := by
  unfold contact;decide +kernel

theorem last_heights :
    ((U 0).height lastCase).val = 21 ∧ ((V 0).height lastCase).val = 3 ∧
    recover a 3 4 0 1 21 3 = lastCase.val := by
  rw [(U 0).identify lastCase (13,9) (by unfold contact;decide +kernel),
    (V 0).identify lastCase (19,22) (by unfold contact;decide +kernel)]
  decide +kernel

theorem odd_heights :
    ((U 1).height oddCase).val = 106 ∧ ((V 1).height oddCase).val = 78 ∧
    recover a 3 4 1 1 106 78 = oddCase.val := by
  rw [(U 1).identify oddCase (88,69) (by unfold contact;decide +kernel),
    (V 1).identify oddCase (84,37) (by unfold contact;decide +kernel)]
  decide +kernel

def row (k : ℕ) (c : Lifts k a) (r : Level 5 k) :=
  (List.range 5).map (fun i => profile c.val (-1,1) (r+stride 5 k*i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem samples :
    row 0 lastCase 1 = [1,1,1,1,6] ∧ row 0 lastCase 3 = [6,1,1,1,1] ∧
    row 1 oddCase 6 = [11,1,1,11,6] ∧ row 1 oddCase 3 = [1,1,11,6,11] := by
  simp only [row,graph_count]
  decide +kernel

theorem cancellation :
    harmonic ((1,1) : Level 5 0 × Level 5 0) (1,0) = 0 ∧
    harmonic ((1,4) : Level 5 0 × Level 5 0) (1,0) = 0 ∧
    profile ((1,1) : Level 5 0 × Level 5 0) (1,0) 1 = 0 ∧
    profile ((1,4) : Level 5 0 × Level 5 0) (1,0) 1 = 2 := by
  refine ⟨no_roots (by decide) (a := a) (by decide +kernel) (k := 0) ⟨(1,1),by decide⟩,
    no_roots (by decide) (p := 5) (a := (1,4)) (by decide +kernel)
      (k := 0) ⟨(1,4),by decide⟩,?_⟩
  decide +kernel

def b : ZMod 5 × ZMod 5 := (3,0)
def M : Mark 0 b := ⟨(0,1),(2,2),by decide,by unfold smooth;decide,
  Or.inr isUnit_one,by unfold ordinary contact;decide +kernel⟩
def N : Mark 0 b := ⟨(0,1),(3,1),by decide,by unfold smooth;decide,
  Or.inr isUnit_one,by unfold ordinary contact;decide +kernel⟩
def left : Lifts 0 b := ⟨(3,20),by decide +kernel⟩
def right : Lifts 0 b := ⟨(8,0),by decide +kernel⟩

theorem four_contacts : ∀ x y : ZMod 5, contact b (0,1) (x,y) ↔
    (x,y) = (2,2) ∨ (x,y) = (2,3) ∨ (x,y) = (3,1) ∨ (x,y) = (3,4) := by
  unfold contact;decide +kernel

theorem equal_differences :
    (M.height left).val = 22 ∧ (N.height left).val = 16 ∧
    (M.height right).val = 7 ∧ (N.height right).val = 1 ∧
    (M.height left).val - (N.height left).val = (M.height right).val - (N.height right).val := by
  rw [M.identify left (7,22) (by unfold contact;decide +kernel),
    N.identify left (18,16) (by unfold contact;decide +kernel),
    M.identify right (17,7) (by unfold contact;decide +kernel),
    N.identify right (8,1) (by unfold contact;decide +kernel)]
  decide +kernel

def spikes (s : List (Level 5 0)) (t : Level 5 0) : ℤ := if t ∈ s then 6 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem two_profiles :
    (fun t => (profile left.val (0,1) t : ℤ)) = spikes [3,9,16,22] ∧
    (fun t => (profile right.val (0,1) t : ℤ)) = spikes [1,7,18,24] := by
  have h (c : Lifts 0 b) (t : Level 5 0) :
      profile c.val (0,1) t = #{x : Level 5 0 | x^3+c.val.1*x+c.val.2 = t^2} := by
    simpa using graph_count c.val 0 t
  simp only [funext_iff,h]
  decide +kernel

theorem four_magnitudes : ‖harmonic left.val (0,1)‖ ≠ ‖harmonic right.val (0,1)‖ := by
  let l := spikes [3,9,16,22]
  let r := spikes [1,7,18,24]
  intro he
  rw [harmonic_profile,harmonic_profile,two_profiles.1,two_profiles.2] at he
  have h : amplitude (correlate l l - correlate r r) = 0 := by
    rw [amplitude_sub,correlation,correlation,product_norm,product_norm,sub_eq_zero]
    exact congrArg (fun x : ℝ => (x:ℂ)^2) he
  have hv : correlate l l 1 = 65 ∧ correlate r r 1 = 65 ∧
      correlate l l 6 = 140 ∧ correlate r r 6 = 115 := by
    unfold l r;decide +kernel
  have e := zero_shift _ h 1
  rw [Pi.sub_apply,Pi.sub_apply,show (1:Level 5 0)+stride 5 0=6 by decide,
    hv.1,hv.2.1,hv.2.2.1,hv.2.2.2] at e
  norm_num at e

end CubicLifts.Five
