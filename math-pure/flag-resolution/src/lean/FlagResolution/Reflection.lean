module

public import FlagResolution.FiniteCost

/-! # Complementarity on a common event for all reflected pairs -/

@[expose] public section
noncomputable section
namespace FlagResolution
open MeasureTheory

theorem Report.tight {P : Law} {f g : Draw → ℝ} {a b : ℝ}
    (x : Report P f a) (y : Report P g b) (h : ∀ w, f w ≤ g w) (e : a=b) :
    ∀ᵐ ω ∂P.μ, f (P.run ω) = g (P.run ω) := by
  have n : ∀ᵐ ω ∂P.μ, 0 ≤ g (P.run ω)-f (P.run ω) :=
    Filter.Eventually.of_forall fun _ => sub_nonneg.mpr (h _)
  have t := (integral_eq_zero_iff_of_nonneg_ae n (y.sub x).int).mp
    ((y.sub x).value.trans (sub_eq_zero.mpr e.symm))
  filter_upwards [t] with w hw
  exact (sub_eq_zero.mp hw).symm

namespace Window
open Report

def window (h : ℝ) : Set ℝ := {-h,0,h}

def fit (h : ℝ) (P : Law) := P.matchesOn (flat Q) (window h)

theorem complement {P : Law} (x y z : Query)
    (g : ∀ w : Draw, w.read x + w.read y - 1 ≤ w.read z)
    (e : P.mean x + P.mean y = 1) (t : P.mean z = 0) :
    ∀ᵐ ω ∂P.μ, (P.run ω).read x + (P.run ω).read y = 1 ∧ (P.run ω).read z = 0 := by
  have a := (((read P x).add (read P y)).sub (const P 1)).tight (read P z) g (by linarith)
  have b := (const P 0).tight (read P z) (fun w => (w.bounded _).1) t.symm
  filter_upwards [a,b] with ω u v
  exact ⟨by linarith,v.symm⟩

variable {P : Law} {h : ℝ} (e : fit h P)
include e

theorem ca {x : ℝ} (p : x ∈ window h) (m : -x ∈ window h) :
    ∀ᵐ ω ∂P.μ, (P.run ω).read (.C x) + (P.run ω).read (.A (-x)) = 1 ∧
      (P.run ω).read (.CA x (-x)) = 0 :=
  complement _ _ _ (fun w => w.ca _ _)
    (by rw [e (.C x) p,e (.A (-x)) m,flat,flat,gaussian_neg]; ring)
    (by rw [e (.CA x (-x)) ⟨p,m⟩]; simp [flat,pair])

theorem cb {x : ℝ} (p : x ∈ window h) (m : -x ∈ window h) :
    ∀ᵐ ω ∂P.μ, (P.run ω).read (.C x) + (P.run ω).read (.B (-x)) = 1 ∧
      (P.run ω).read (.CB x (-x)) = 0 :=
  complement _ _ _ (fun w => w.cb _ _)
    (by rw [e (.C x) p,e (.B (-x)) m,flat,flat,gaussian_neg]; ring)
    (by rw [e (.CB x (-x)) ⟨p,m⟩]; simp [flat,pair])

theorem ab {x : ℝ} (p : x ∈ window h) (m : -x ∈ window h) :
    ∀ᵐ ω ∂P.μ, (P.run ω).read (.A x) + (P.run ω).read (.B (-x)) = 1 ∧
      (P.run ω).read (.AB x (-x)) = 0 :=
  complement _ _ _ (fun w => w.ab _ _)
    (by rw [e (.A x) p,e (.B (-x)) m,flat,flat,gaussian_neg]; ring)
    (by rw [e (.AB x (-x)) ⟨p,m⟩]; simp [flat,pair])

end Window
end FlagResolution
