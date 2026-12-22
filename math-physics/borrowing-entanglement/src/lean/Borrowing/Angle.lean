module

public import Borrowing.Rotation

@[expose] public section

/-! A one-sided threshold bound for every correlation in [0,1]. -/
noncomputable section
namespace Borrowing
open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrated_exits {a c : E} {θ : ℝ} (hθ : 0 ≤ θ) (h : ⟪a,c⟫ = 0)
    (he : ⟪c,c⟫ = ⟪a,a⟫) (t : ℝ) (N : ℕ) :
    N*exitMass a (spin a c θ) t ≤ N*(θ/(2*π)) + 1 := by
  let f := fun j : ℕ => spin a c (j*θ)
  let g := fun (j : ℕ) (z : E) => exitFlag t ⟪z,f j⟫ ⟪z,f (j+1)⟫
  have hm : ∀ j ∈ range N, Integrable (g j) (stdGaussian E) :=
    fun j _ => integrable_exit _ _ _
  have hv : ∀ j, ∫ z, g j z ∂stdGaussian E = exitMass a (spin a c θ) t := by
    intro j
    dsimp only [g,f]
    rw [exit_integral,show (j+1:ℕ)*θ = j*θ+θ by push_cast; ring,rotated_exit h he]
  have ht : (fun z => ∑ j ∈ range N, g j z) ≤ (fun _ => N*(θ/(2*π)) + 1) := by
    intro z
    simp only [g,f,projection_spin]
    exact oscillation_exits _ _ _ hθ N
  have hi := integral_mono (integrable_finsetSum (range N) hm) (integrable_const _) ht
  rw [integral_finsetSum (range N) hm] at hi
  simpa [hv] using hi

theorem rotation_bound {a c : E} {θ : ℝ} (hθ : 0 ≤ θ) (h : ⟪a,c⟫ = 0)
    (he : ⟪c,c⟫ = ⟪a,a⟫) (t : ℝ) : exitMass a (spin a c θ) t ≤ θ/(2*π) := by
  by_contra! hh
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(exitMass a (spin a c θ) t - θ/(2*π)))
  rw [div_lt_iff₀ (sub_pos.mpr hh)] at hN
  linarith only [hN,integrated_exits hθ h he t N]

theorem exit_same (a : E) (t : ℝ) : exitMass a a t = 0 := by
  rw [← exit_integral]
  have he : ∀ x, exitFlag t x x = 0 :=
    fun x => ite_eq_right (fun h => h.2.not_ge h.1)
  simp only [he,integral_zero]

theorem gaussian_angle {a b : E} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (h : ⟪a,b⟫ = ρ * ⟪a,a⟫) (he : ⟪b,b⟫ = ⟪a,a⟫) (t : ℝ) :
    exitMass a b t ≤ arccos ρ/(2*π) := by
  rcases hρ'.eq_or_lt with heq|hlt
  · subst ρ
    have hg : b = a := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜:=ℝ)).mp
      rw [inner_sub_right,inner_sub_left,inner_sub_left,real_inner_comm a b,h,he]
      ring
    rw [hg,exit_same,arccos_one,zero_div]
  · have ht := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hlt) (arccos_lt_pi.mpr (by linarith))
    obtain ⟨c,hc,hc',rfl⟩ := spin_representation ht (a:=a) (b:=b)
      (by rw [cos_arccos (by linarith) hρ',h]) he
    exact rotation_bound (arccos_nonneg _) hc hc' t

def upperStep (a : E) (t : ℝ) := {z : E | t ≤ ⟪z,a⟫}

theorem step_difference (a b : E) (t : ℝ) :
    (stdGaussian E).real (upperStep a t) -
    (stdGaussian E).real (upperStep a t ∩ upperStep b t) = exitMass a b t := by
  have hm : ∀ v : E, MeasurableSet (upperStep v t) :=
    fun v => measurableSet_le measurable_const (by fun_prop)
  rw [← measureReal_sdiff Set.inter_subset_left ((hm _).inter (hm _)),exitMass,joint,
    measureReal_def,measureReal_def,Measure.map_apply (measurable_projectionPair a b)
      (measurable_sector t)]
  congr 2
  ext z
  simp only [upperStep,Set.mem_sdiff,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,
    sector,projectionPair,not_and,not_le]
  tauto

end Borrowing
