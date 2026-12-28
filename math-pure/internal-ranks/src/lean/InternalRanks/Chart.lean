module

public import InternalRanks.Columns

@[expose] public section
noncomputable section
namespace InternalRanks


variable {ι R Z T : Type*} [AddCommGroup R]

def offsets (e : ι → R) (base i : ι) := e i - e base

def restore (d : ι → R) (j : ι) (a : R) (i : ι) := a - d j + d i

theorem recover (e : ι → R) (base j : ι) :
    restore (offsets e base) j (e j) = e := by
  funext i
  simp only [restore,offsets]
  abel

theorem selected (d : ι → R) (j : ι) (a : R) : restore d j a j = a := by
  simp [restore]

theorem normalized (d : ι → R) (base j : ι) (a : R) (h : d base = 0) :
    offsets (restore d j a) base = d := by
  funext i
  simp only [restore,offsets,h]
  abel

theorem translate (e : ι → R) (base : ι) (x : R) :
    offsets (fun i => e i + x) base = offsets e base := by
  funext i
  simp [offsets]

/-- In the chart at J, the two groups of digits have the same alphabet. -/
def exchange (x : (ι × Z) × (R × T) × (R × T)) := (x.1,x.2.2,x.2.1)

omit [AddCommGroup R] in
theorem twice (x : (ι × Z) × (R × T) × (R × T)) :
    exchange (exchange x) = x := rfl

omit [AddCommGroup R] in
theorem crossed (j : ι) (z : Z) (δ e : R) (s r : T) :
    (exchange ((j,z),(δ,s),(e,r))).2.2 = (δ,s) := rfl

theorem chart_size (b u k : ℕ) :
    u^(k+1)*b^k*b = (u*b)^(k+1) := by
  rw [mul_pow, pow_succ b,mul_assoc]

theorem flat (h l c : ℝ) (mass : c = h-l) :
    (h+h-2*c)+(h+h-2*c) = 4*l := by linarith

end InternalRanks
