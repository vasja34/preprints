module

public import FlagResolution.WindowBounds

/-! # Reading three Gaussian masses from the integer statistics -/

@[expose] public section
noncomputable section
namespace FlagResolution

open MeasureTheory
theorem Report.ae_le {P : Law} {f g : Draw → ℝ} {a b : ℝ}
    (x : Report P f a) (y : Report P g b) (h : ∀ᵐ ω ∂P.μ, f (P.run ω) ≤ g (P.run ω)) :
    a ≤ b := by
  rw [← x.value,← y.value]
  exact integral_mono_ae x.int y.int h

namespace Window
open Report

theorem event_report (P : Law) (k : ℕ) : Report P (event k) (P.tail k) := by
  let t := {w | k ≤ (P.run w).dim}
  have hs : MeasurableSet t := measurableSet_le measurable_const P.size
  have eq : (fun w => event k (P.run w)) = t.indicator (fun _ => (1:ℝ)) := by
    ext w
    simp [event,t,Set.indicator_apply]
  constructor
  · rw [eq]
    exact (integrable_const _).indicator hs
  · rw [eq]
    exact integral_indicator_one hs

def m₀ (h : ℝ) := 1/2-Q h
def m₁ (h : ℝ) := Q h-Q (2*h)
def m₂ (h : ℝ) := Q (2*h)-Q (3*h)

variable {h : ℝ} {P : Law} (hp : 0 < h) (e : fit h P)
include e

theorem x_mean : Report P (fun w => x h w.read) (m₀ h) := by
  have t := (read P (.C (-h))).sub (read P (.C 0))
  rw [e (.C (-h)) (by simp [Query.onSet,window]),e (.C 0) (by simp [Query.onSet,window]),
    flat,flat,gaussian_half,gaussian_neg,show 1-Q h-1/2=m₀ h by unfold m₀; ring] at t
  exact t

include hp

theorem s_mean : Report P (fun w => s h w.read) (m₀ h-m₁ h) := by
  have a := ((((read P (cornerA h)).add (read P (cornerB h))).add
    (read P (cornerC h))).mul (1/3))
  have v : inside (-h) 0 (-h) := ⟨by linarith,by linarith,by linarith⟩
  have u : inside (-h) (-h) 0 := ⟨by linarith,by linarith,by linarith⟩
  have l : inside 0 (-h) (-h) := ⟨by linarith,by linarith,by linarith⟩
  have b : (1:ℝ)/3*(P.mean (cornerA h)+P.mean (cornerB h)+P.mean (cornerC h)) =
      m₀ h-m₁ h := by
    rw [e (cornerA h) (by simp [cornerA,window,Query.onSet]),
      e (cornerB h) (by simp [cornerB,window,Query.onSet]),
      e (cornerC h) (by simp [cornerC,window,Query.onSet])]
    simp only [cornerA,cornerB,cornerC,flat,v,u,l,ite_true,add_zero,zero_add,
      show -(-h+-h) = 2*h by ring,gaussian_neg,gaussian_half,m₀,m₁]
    ring
  rw [b] at a
  exact a

theorem t_mean : Report P (fun w => w.read (deep h)) (2*m₀ h-m₁ h-m₂ h) := by
  have v : inside (-h) (-h) (-h) := ⟨by linarith,by linarith,by linarith⟩
  have a : P.mean (deep h) = 2*m₀ h-m₁ h-m₂ h := by
    rw [e (deep h) (by simp [deep,window,Query.onSet]),deep,flat,ite_eq_left v,
      show -(-h+-h+-h) = 3*h by ring,gaussian_neg]
    unfold m₀ m₁ m₂
    ring
  rw [← a]
  exact read P _

theorem y_mean : Report P (fun w => y h w.read) (m₁ h) := by
  have l := (x_mean e).sub (s_mean hp e)
  rw [sub_sub_cancel] at l
  exact l

theorem z_mean : Report P (fun w => z h w.read) (m₂ h) := by
  have l := ((x_mean e).add (s_mean hp e)).sub (t_mean hp e)
  rw [show m₀ h+(m₀ h-m₁ h)-(2*m₀ h-m₁ h-m₂ h)=m₂ h by ring] at l
  exact l

end Window
end FlagResolution
