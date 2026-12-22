module

public import CubicLifts.Rank

/-! Each obstruction drops a different hypothesis of the rank test.
The direction is y, the known parameter is 0 and the single column
is nonzero on at least one contact. -/

@[expose] public section
namespace CubicLifts.Hypotheses
open Family Polynomial
noncomputable section
variable {K : Type} [Field K]

def check (f h : K[X]) (transverse second unique : Prop) : Prop :=
  (∃ x t, critical f 0 x t ∧ h.eval x ≠ 0) ∧
  ((∀ x t, critical f 0 x t → -2*t ≠ 0) ↔ transverse) ∧
  ((∀ x t, critical f 0 x t → (derivative (derivative f)).eval x ≠ 0) ↔ second) ∧
  ((∀ x y t, critical f 0 x t → critical f 0 y t → x = y) ↔ unique)

def share {p e : ℕ} [Fact p.Prime] (f h : (Level p e)[X]) (u v : Level p e) : Prop :=
  u ≠ v ∧ reduce p e u = 0 ∧ reduce p e v = 0 ∧
  ∀ t, counts (f+C u*h) 0 t = counts (f+C v*h) 0 t

theorem constant_slope (f : K[X]) (a b : K) :
    critical f 0 a b ↔ f.eval a = b^2 ∧ (derivative f).eval a = 0 := by
  simp [critical,line_prime,line_eval,sub_eq_zero]

instance three : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem separation :
    check (((X^2-1)^2+1) : (ZMod 3)[X]) X True True False ∧
    share (p := 3) (e := 0) ((X^2-1)^2+1) X 3 6 := by
  simp [check,constant_slope,derivative_pow,derivative_mul,share,counts,line_eval]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

theorem transverse :
    check (X^2 : (ZMod 3)[X]) 1 False True True ∧
    share (p := 3) (e := 0) (X^2) 1 3 6 := by
  simp [check,constant_slope,derivative_pow,derivative_mul,share,counts,line_eval]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem curvature :
    check ((1+X^3) : (ZMod 5)[X]) (1+X) True False True ∧
    share (p := 5) (e := 1) (1+X^3) (1+X) 5 30 := by
  simp [check,constant_slope,derivative_pow,derivative_mul,share,counts,line_eval]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

end
end CubicLifts.Hypotheses
