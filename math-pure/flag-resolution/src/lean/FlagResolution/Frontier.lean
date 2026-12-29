module

public import FlagResolution.Blend

/-! # The efficient segment and the strict gain over minimum intersections -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open MeasureTheory

variable (K : Type) [Field K] {h v : ℝ} (hp : 0 < h) (l : floor6 h ≤ v) (t : v ≤ m₂ h)
include hp l t

theorem portfolio :
    ∃ d : Deck K, d.right h ∧ d.cost 4 = frontier4 h v ∧ d.cost 6 = 6*v ∧
      (∀ j, (d.draw j).dim = 2 ∨ (d.draw j).dim = 4 ∨ (d.draw j).dim = 6) ∧
      (v = m₂ h → ∀ᵐ ω ∂d.model.μ, minimal h (d.model.run ω)) := by
  choose draw field dim display using seven K hp
  let d : Deck K := ⟨Fin 7,weight h v,draw,field,
    fun j => by rw [dim]; have := small j; omega,weight_nn l t,weight_sum h v⟩
  refine ⟨d,fun i hi => (blend h v display).eq_on (gaussian_panel hp) hi,?_,?_,?_,?_⟩
  · change ∑ j, weight h v j*(if 4 ≤ (draw j).dim then (1:ℝ) else 0) = _
    simp_rw [dim]
    exact (weighted_cost h v).1
  · change ∑ j, weight h v j*(if 6 ≤ (draw j).dim then (1:ℝ) else 0) = _
    simp_rw [dim]
    exact (weighted_cost h v).2
  · intro j
    change (draw j).dim = 2 ∨ (draw j).dim = 4 ∨ (draw j).dim = 6
    rw [dim]
    exact small j
  intro r
  apply d.on_support
  intro j p
  change 0 < weight h v j at p
  rw [r] at p
  obtain ⟨u,e⟩ := supported_regular p
  have k := display j
  rw [e] at k
  exact k.minimum

theorem attained :
    ∃ P : Law, Finite P.Ω ∧ (∀ ω, (P.run ω).scalars = ⟨K,inferInstance⟩ ∧ (P.run ω).dim ≤ 6) ∧ fit h P ∧
      P.tail 4 = frontier4 h v ∧ P.tail 6 = 6*v ∧
      (v = m₂ h → ∀ᵐ ω ∂P.μ, minimal h (P.run ω)) := by
  obtain ⟨d,e,a,b,c,k⟩ := portfolio K hp l t
  refine ⟨d.model,d.finite_model,?_,d.model_fit e,(d.model_cost 4).trans a,
    (d.model_cost 6).trans b,k⟩
  intro j
  change (d.draw j).scalars = ⟨K,inferInstance⟩ ∧ (d.draw j).dim ≤ 6
  exact ⟨d.field j,by have := c j; omega⟩

omit l t in
theorem strict_improvement :
    ∃ P : Law, (∀ ω, (P.run ω).scalars = ⟨K,inferInstance⟩) ∧ fit h P ∧ P.tail 6 = 6*floor6 h ∧
      ∀ G : Law, fit h G → (∀ᵐ ω ∂G.μ, minimal h (G.run ω)) → P.tail 6 < G.tail 6 := by
  obtain ⟨P,_,c,e,_,b,_⟩ := attained K hp le_rfl (gap_pos hp).le
  exact ⟨P,fun ω => (c ω).1,e,b,fun G f q => by linarith [minimal_bound hp f q,gap_pos hp]⟩

omit hp l t in
theorem efficient {P : Law} (g : 0 < h) (e : fit h P) (a : P.tail 4 ≤ frontier4 h v)
    (b : P.tail 6 ≤ 6*v) : P.tail 4 = frontier4 h v ∧ P.tail 6 = 6*v := by
  have f := (tail_bounds g e).mix
  unfold frontier4 at a ⊢
  constructor <;> linarith

end FlagResolution.Window
