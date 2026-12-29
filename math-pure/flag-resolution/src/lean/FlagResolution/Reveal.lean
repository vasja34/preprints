module

public import FlagResolution.Hidden

/-! # Identification on the efficient segment and a bound away from it -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open MeasureTheory Report

def incidence (P : Law) (h : ℝ) := P.μ.real {ω | special h (P.run ω)}

theorem mark_report (P : Law) (h : ℝ) : Report P (mark h) (incidence P h) := by
  classical
  have a : Measurable (fun i : P.Ω => ((P.run i).dim:ℝ)) :=
    (measurable_of_countable (f := fun k : ℕ => (k:ℝ))).comp P.size
  have b (i : Query) : AEMeasurable (fun ω => ((P.run ω).count i:ℝ)) P.μ :=
    ((P.records i).aemeasurable.mul a.aemeasurable).congr
      (Filter.Eventually.of_forall fun ω => scale_id (P.run ω) i)
  have k : NullMeasurableSet {ω | special h (P.run ω)} P.μ := by
    have t : NullMeasurableSet {ω | (P.run ω).dim = 4 ∧ ((P.run ω).count (deep h):ℝ) = 1 ∧
      ((P.run ω).count (cornerA h):ℝ)+(P.run ω).count (cornerB h)+(P.run ω).count (cornerC h) = 1}
      P.μ := (nullMeasurableSet_eq_fun P.size.aemeasurable aemeasurable_const).inter
        ((nullMeasurableSet_eq_fun (b _) aemeasurable_const).inter
        (nullMeasurableSet_eq_fun (((b _).add (b _)).add (b _)) aemeasurable_const))
    simpa only [special,← Int.cast_add,Int.cast_eq_one] using t
  have e : (fun ω => mark h (P.run ω)) = {ω | special h (P.run ω)}.indicator
      (fun _ => (1:ℝ)) := by
    ext ω
    simp [mark,Set.indicator_apply]
  constructor
  · rw [e]
    exact (integrable_const _).indicator₀ k
  rw [e,integral_indicator₀ k,setIntegral_const,smul_eq_mul,mul_one]
  rfl

def excess (P : Law) (h : ℝ) := P.tail 4 + (1/3)*P.tail 6 - 4*(m₁ h+m₂ h)

theorem distance_mean {P : Law} {h : ℝ} (hp : 0 < h) (e : fit h P) :
    Report P (distance h) (excess P h) :=
  ((event_report P 4).add ((event_report P 6).mul (1/3))).sub
    (((y_mean hp e).add (z_mean hp e)).mul 4)

theorem reveal {P : Law} {h : ℝ} (hp : 0 < h) (e : fit h P) :
    0 ≤ incidence P h - 12*m₂ h + 2*P.tail 6 ∧
      incidence P h - 12*m₂ h + 2*P.tail 6 ≤ 6*excess P h := by
  have r : Report P (residual h) (incidence P h - 12*m₂ h + 2*P.tail 6) :=
    ((mark_report P h).sub ((z_mean hp e).mul 12)).add ((event_report P 6).mul 2)
  have t := (balance e).mono fun _ v => hidden_bounds v hp
  exact ⟨(const P 0).ae_le r (t.mono fun _ w => w.1),
    r.ae_le ((distance_mean hp e).mul 6) (t.mono fun _ w => w.2)⟩

theorem identified {P : Law} {h v : ℝ} (hp : 0 < h) (e : fit h P)
    (a : P.tail 4 = frontier4 h v) (b : P.tail 6 = 6*v) :
    incidence P h = 12*(m₂ h - v) := by
  obtain ⟨l,t⟩ := reveal hp e
  unfold excess at t
  unfold frontier4 at a
  linarith

end FlagResolution.Window
