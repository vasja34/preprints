module

public import FlagResolution.Reveal

/-! # Divisibility and intersection ranks of large draws in an efficient law -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open MeasureTheory

theorem equality_case {h : ℝ} {w : Draw} (hw : Balanced h w) (hp : 0 < h)
    (e : distance h w = 0) (d : 6 ≤ w.dim) :
    6 ∣ w.dim ∧ x h w.read = 1/6 ∧ w.count (deep h) = 0 := by
  have k := w.dim_pos
  let u := ranks hw hp
  have a : 3*y h w.read*w.dim = 3*(u.r:ℝ)-u.p := (scaled hw hp).2.1
  have b : 3*z h w.read*w.dim = 3*(u.r:ℝ)+u.p-3*u.t := (scaled hw hp).2.2
  have c : 3*x h w.read*w.dim = 3*(u.r:ℝ) := (scaled hw hp).1
  rw [distance,event,event,ite_eq_left d,ite_eq_left (by omega : 4 ≤ w.dim)] at e
  have s : (w.dim:ℝ) = 6*u.r - 3*u.t := by linarith [congrArg (fun q : ℝ => q*w.dim) e]
  have t : (w.dim:ℤ) = 6*u.r - 3*u.t := by exact_mod_cast s
  have hz : u.t = 0 ∧ u.n = 3*u.r := by
    have l := u.cost
    have m := u.tn
    have f := u.even
    omega
  have r : (w.dim:ℤ) = 6*u.r := by omega
  refine ⟨?_,?_,hz.1⟩
  · exact_mod_cast (show (6:ℤ) ∣ w.dim from ⟨u.r,r⟩)
  · apply mul_right_cancel₀ k.ne'
    have l : (w.dim:ℝ) = 6*u.r := by exact_mod_cast r
    linarith

theorem rigidity {h : ℝ} {P : Law} (hp : 0 < h) (e : fit h P) (g : excess P h = 0) :
    ∀ᵐ ω ∂P.μ, 6 ≤ (P.run ω).dim →
      6 ∣ (P.run ω).dim ∧ x h (P.run ω).read = 1/6 ∧ (P.run ω).count (deep h) = 0 := by
  have v := distance_mean hp e
  have k : ∀ᵐ ω ∂P.μ, 0 ≤ distance h (P.run ω) := by
    filter_upwards [balance e] with ω l
    have y := (bounds l hp).mix
    exact sub_nonneg.mpr y
  have t := (integral_eq_zero_iff_of_nonneg_ae k v.int).mp (v.value.trans g)
  filter_upwards [balance e,t] with ω l a
  exact equality_case l hp a

end FlagResolution.Window
