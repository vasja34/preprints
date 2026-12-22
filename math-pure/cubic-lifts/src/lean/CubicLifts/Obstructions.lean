module

public import CubicLifts.Hypotheses
public import CubicLifts.Affine

/-! The three examples really have full column rank in the observation
model, despite failing to separate even full profiles. -/
@[expose] public section
namespace CubicLifts.Hypotheses
open Family Polynomial
variable {p k : ℕ} [Fact p.Prime]

def Failure (f h : (Level p k)[X]) : Prop :=
  Full f (fun _ : Unit => h) (fun _ : Unit => 0) 0 ∧
  ¬Function.Injective (observe f (fun _ : Unit => h) (fun _ : Unit => 0) 0)

theorem obstruction {f h : (Level p k)[X]} {u v : Level p k} {A B D : Prop}
    (hc : check (f.map (reduce p k)) (h.map (reduce p k)) A B D)
    (he : share f h u v) : Failure f h := by
  obtain ⟨a,b,ha,hn⟩ := hc.1
  obtain ⟨huv,hu,hv,eq⟩ := he
  constructor
  · intro z hz
    have e := hz () a b (by simpa [base,model] using ha)
    funext i
    cases i
    simpa [hn] using e
  · let w (t : Level p k) (ht : reduce p k t = 0) :
        Fibre k (0 : Unit → ZMod p) := ⟨fun _ => t,by funext i;simp [ht]⟩
    intro hi
    have hh : w u hu = w v hv := by
      apply hi
      funext j
      simp only [observe,model,w,Fintype.sum_unique,response,eq]
    exact huv (congrFun (congrArg Subtype.val hh) ())

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem failures :
    Failure (p := 3) (k := 0) ((X^2-1)^2+1) X ∧
    Failure (p := 3) (k := 0) (X^2) 1 ∧
    Failure (p := 5) (k := 1) (1+X^3) (1+X) := by
  exact ⟨obstruction (by simpa using separation.1) separation.2,
    obstruction (by simpa using transverse.1) transverse.2,
    obstruction (by simpa using curvature.1) curvature.2⟩

end CubicLifts.Hypotheses
