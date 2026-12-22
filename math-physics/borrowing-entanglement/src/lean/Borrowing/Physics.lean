module

public import Borrowing.State

@[expose] public section

/-! Optimization over genuine pairs of local linear isometries. -/
noncomputable section
namespace Borrowing
open Finset
open scoped ComplexConjugate InnerProductSpace TensorProduct

variable {E F X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
variable {n m : ℕ}

/-- A catalyst and a pair on separate registers, grouped by laboratory. -/
theorem product_registers (w : Catalyst n) (p : Spectrum m)
    (u : Fin n → E) (v : Fin n → F) (x : Fin m → X) (y : Fin m → Y) :
    schmidt (product w p)
      ((fun ij => u ij.1 ⊗ₜ[ℂ] x ij.2) ∘ finProdFinEquiv.symm)
      ((fun ij => v ij.1 ⊗ₜ[ℂ] y ij.2) ∘ finProdFinEquiv.symm) =
      ∑ i, ∑ j, ((w i * Real.sqrt (p j) : ℝ) : ℂ) •
        ((u i ⊗ₜ[ℂ] x j) ⊗ₜ[ℂ] (v i ⊗ₜ[ℂ] y j)) := by
  unfold schmidt
  rw [← Equiv.sum_comp (finProdFinEquiv (m := n) (n := m)), Fintype.sum_prod_type]
  simp [product]

/-- Orthonormality of the grouped product coordinates. -/
theorem product_frame {u : Fin n → E} {x : Fin m → X}
    (hu : Orthonormal ℂ u) (hx : Orthonormal ℂ x) :
    Orthonormal ℂ ((fun ij => u ij.1 ⊗ₜ[ℂ] x ij.2) ∘ finProdFinEquiv.symm) :=
  (hu.tmul hx).comp _ finProdFinEquiv.symm.injective

/-- The two isometries act separately. No register is traced out. -/
def output (w : Catalyst n) (r : Spectrum m)
    (b : OrthonormalBasis (Fin (n*m)) ℂ E) (c : OrthonormalBasis (Fin (n*m)) ℂ F)
    (U : E →ₗᵢ[ℂ] X) (V : F →ₗᵢ[ℂ] Y) :=
  TensorProduct.map U.toLinearMap V.toLinearMap (schmidt (product w r) b c)

/-- A target written in decreasing Schmidt order. -/
def target (w : Catalyst n) (p : Spectrum m) (x : Fin (n*m) → X) (y : Fin (n*m) → Y) :=
  schmidt (branch w p) x y

variable (w : Catalyst n) (r p : Spectrum m)
  (b : OrthonormalBasis (Fin (n*m)) ℂ E) (c : OrthonormalBasis (Fin (n*m)) ℂ F)
  {x : Fin (n*m) → X} {y : Fin (n*m) → Y}

theorem output_coordinates (U : E →ₗᵢ[ℂ] X) (V : F →ₗᵢ[ℂ] Y) :
    output w r b c U V = target w r (U ∘ b ∘ Tuple.sortDesc (product w r))
      (V ∘ c ∘ Tuple.sortDesc (product w r)) := by
  unfold output target branch
  rw [← Function.comp_assoc, ← Function.comp_assoc (f := V), sorted_frame]
  simp [schmidt, map_sum, TensorProduct.map_tmul]
  rfl

theorem output_unit (U : E →ₗᵢ[ℂ] X) (V : F →ₗᵢ[ℂ] Y) :
    ‖output w r b c U V‖ ^ 2 = 1 := by
  rw [output_coordinates]
  exact schmidt_unit (branch_unit w r)
    ((b.orthonormal.comp _ (Tuple.sortDesc _).injective).comp_linearIsometry U)
    ((c.orthonormal.comp _ (Tuple.sortDesc _).injective).comp_linearIsometry V)

theorem realize_target (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    ∃ (U : E →ₗᵢ[ℂ] X) (V : F →ₗᵢ[ℂ] Y), output w r b c U V = target w r x y := by
  let e := Tuple.sortDesc (product w r)
  obtain ⟨U,hU⟩ := realize_frame b (hx.comp _ e.symm.injective)
  obtain ⟨V,hV⟩ := realize_frame c (hy.comp _ e.symm.injective)
  refine ⟨U,V,?_⟩
  rw [output_coordinates]
  change target w r ((U ∘ b) ∘ e) ((V ∘ c) ∘ e) = _
  rw [hU,hV]
  simp [Function.comp_def]

theorem aligned_value (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    ⟪target w r x y, target w p x y⟫_ℂ = (overlap w r p : ℂ) :=
  inner_aligned _ _ hx hy

/-- The maximum is the unsquared overlap, for arbitrary ambient output spaces. -/
theorem physical_overlap (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    IsGreatest {f : ℝ | ∃ (U : E →ₗᵢ[ℂ] X) (V : F →ₗᵢ[ℂ] Y),
      f = ‖⟪output w r b c U V, target w p x y⟫_ℂ‖} (overlap w r p) := by
  constructor
  · obtain ⟨U,V,h⟩ := realize_target w r b c hx hy
    refine ⟨U,V,?_⟩
    rw [h, aligned_value w r p hx hy, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (overlap_nonneg _ _ _)]
  · rintro _ ⟨U,V,rfl⟩
    rw [output_coordinates]
    exact schmidt_bound (branch_ordered w r) (branch_ordered w p)
      (branch_nonneg w r) (branch_nonneg w p)
      ((b.orthonormal.comp _ (Tuple.sortDesc _).injective).comp_linearIsometry U)
      ((c.orthonormal.comp _ (Tuple.sortDesc _).injective).comp_linearIsometry V) hx hy

theorem phase_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {z : ℂ} (hz : ‖z‖ = 1) (a d : H) :
    ‖⟪z • a, d⟫_ℂ‖ = ‖⟪a,d⟫_ℂ‖ := by
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, hz, one_mul]

/-- Optimize the norm of the entire difference over the two isometries and a unit phase. -/
theorem physical_error (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    IsLeast {d : ℝ | ∃ (U : E →ₗᵢ[ℂ] X) (V : F →ₗᵢ[ℂ] Y) (z : ℂ), ‖z‖ = 1 ∧
      d = ‖z • output w r b c U V - target w p x y‖} (cost w r p) := by
  have hunit : ‖target w p x y‖^2 = 1 := schmidt_unit (branch_unit w p) hx hy
  have hcost := overlap_cost w r p
  have hpos := cost_nonneg w r p
  constructor
  · obtain ⟨U,V,h⟩ := realize_target w r b c hx hy
    refine ⟨U,V,1,norm_one,?_⟩
    apply (sq_eq_sq₀ hpos (norm_nonneg _)).mp
    rw [one_smul, norm_sub_sq (𝕜 := ℂ), output_unit, hunit, h, aligned_value w r p hx hy]
    change _ = 1 - 2 * (overlap w r p : ℂ).re + 1
    rw [Complex.ofReal_re]
    linarith
  · rintro _ ⟨U,V,z,hz,rfl⟩
    have hbound := (physical_overlap w r p b c hx hy).2
      (show ‖⟪output w r b c U V, target w p x y⟫_ℂ‖ ∈ _ from ⟨U,V,rfl⟩)
    have hreal := Complex.re_le_norm ⟪z • output w r b c U V, target w p x y⟫_ℂ
    apply (sq_le_sq₀ hpos (norm_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hz, one_mul, output_unit, hunit]
    have hnorm := hreal.trans ((phase_norm hz (output w r b c U V) (target w p x y)).le.trans hbound)
    change _ ≤ 1 - 2 * (⟪z • output w r b c U V, target w p x y⟫_ℂ).re + 1
    linarith only [hcost, hnorm]

end Borrowing
