module

public import Borrowing.Flow

@[expose] public section

/-! Monotonicity and substitution with finitely many corners. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory Set Filter

theorem piecewise_increase {f : ℝ → ℝ} (hc : Continuous f) {s : Set ℝ} (hs : s.Finite)
    {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, x ∉ s → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  induction s, hs using Set.Finite.induction_on generalizing a b with
  | empty =>
    have hm : MonotoneOn f (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
      · rw [interior_Icc]
        intro x hx
        obtain ⟨d,h,_⟩ := hd x hx (notMem_empty _)
        exact h.differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro x hx
      obtain ⟨d,h,h'⟩ := hd x hx (notMem_empty _)
      rwa [h.deriv]
    exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | @insert z s hz hs ih =>
    by_cases h : z ∈ Ioo a b
    · apply le_trans (b:=f z)
      · apply ih h.1.le
        intro x hx hx'
        exact hd x ⟨hx.1,hx.2.trans h.2⟩ (by simp [hx.2.ne,hx'])
      · apply ih h.2.le
        intro x hx hx'
        exact hd x ⟨h.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',hx'])
    apply ih hab
    intro x hx hx'
    have hne : x ≠ z := fun he => h (he ▸ hx)
    exact hd x hx (by simp [hne,hx'])

theorem cofinite_increase {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ᶠ x in cofinite, ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) : Monotone f := by
  intro a b hab
  apply piecewise_increase hc (eventually_cofinite.mp hd) hab
  exact fun _ _ h => not_not.mp h

theorem outside_finite {s t : Set ℝ} (ht : t.Finite) : s \ t =ᵐ[volume] s := by
  filter_upwards [show ∀ᵐ x : ℝ, x ∉ t from by
    rw [ae_iff]
    simpa using ht.measure_zero volume] with x hx
  simp [hx]

theorem cofinite_substitution {f d : ℝ → ℝ} (hm : StrictMono f) (hr : range f = Ioi 0)
    (hd : ∀ᶠ x in cofinite, HasDerivAt f (d x) x ∧ 0 ≤ d x) (g : ℝ → ℝ)
    (hg : Integrable g ray) :
    Integrable (fun x => d x * g (f x)) ∧ (∫ x, d x * g (f x)) = ∫ y, g y ∂ray := by
  let E := {x | ¬ (HasDerivAt f (d x) x ∧ 0 ≤ d x)}
  let S := univ \ E
  have hE : E.Finite := eventually_cofinite.mp hd
  have hS : MeasurableSet S := MeasurableSet.univ.diff hE.measurableSet
  have hc (x) (hx : x ∈ S) : HasDerivAt f (d x) x ∧ 0 ≤ d x := not_not.mp hx.2
  have hder : ∀ x ∈ S, HasDerivWithinAt f (d x) S x :=
    fun x hx => (hc x hx).1.hasDerivWithinAt
  have hI : f '' S =ᵐ[volume] Ioi (0:ℝ) := by
    rw [show S = univ \ E from rfl,image_sdiff hm.injective,image_univ,hr]
    exact outside_finite (hE.image f)
  have hT : S =ᵐ[volume] univ := outside_finite hE
  have hG : IntegrableOn g (f '' S) := (integrableOn_congr_set_ae hI).mpr hg
  have hi := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hS hder
    (hm.monotone.monotoneOn _) g).mp hG
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn hS hder (hm.monotone.monotoneOn _) g
  rw [integrableOn_congr_set_ae hT,integrableOn_univ] at hi
  rw [setIntegral_congr_set hI,setIntegral_congr_set hT,setIntegral_univ] at he
  exact ⟨hi,he.symm⟩

end Borrowing
