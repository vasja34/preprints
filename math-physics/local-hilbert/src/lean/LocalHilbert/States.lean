module

public import LocalHilbert.Roots
public import LocalHilbert.Local

/-! The targets are ordinary finite complex density matrices, including singular ones. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Quantum
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev State (ι : Type) [Fintype ι] := { X : Op ι // X.PosSemidef ∧ X.trace = 1 }

def root (ρ : State ι) := CFC.sqrt ρ.val

theorem root_positive (ρ : State ι) : PosSemidef (root ρ) :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

theorem root_sq (ρ : State ι) : root ρ * root ρ = ρ.val :=
  CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr ρ.property.1)

theorem normalized (ρ : State ι) : rt (root ρ * root ρ) = 1 := by
  rw [root_sq,rt,ρ.property.2,Complex.one_re]

def lift (ρ : State ι) := pack (root ρ)

def td (ρ σ : State ι) :=
  total (ρ.property.1.isHermitian.sub σ.property.1.isHermitian) / 2

theorem nonneg (ρ σ : State ι) : 0 ≤ td ρ σ := by
  unfold td total
  positivity

theorem estimates (ρ σ : State ι) :
    td ρ σ ≤ dist (lift ρ) (lift σ) ∧ dist (lift ρ) (lift σ)^2 ≤ 2 * td ρ σ := by
  have h : (root ρ * root ρ - root σ * root σ).IsHermitian := by
    rw [root_sq,root_sq]
    exact ρ.property.1.isHermitian.sub σ.property.1.isHermitian
  have h₁ := forward (root_positive ρ) (root_positive σ) (normalized ρ) (normalized σ) h
  have h₂ := reverse (root_positive ρ) (root_positive σ) h
  have ht : total h = 2 * td ρ σ := by
    unfold td
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hc {X Y : Op ι} (hx : X.IsHermitian) (hy : Y.IsHermitian) (e : X=Y) :
        total hx = total hy := by subst Y; rfl
    apply hc
    rw [root_sq,root_sq]
  rw [ht] at h₁ h₂
  exact ⟨le_of_mul_le_mul_left h₁ (by norm_num),h₂⟩

theorem finite_collapse {k : ℕ} (T : Vec k ≃ₗ[Bit] Vec k) (ρ : Mat k → State ι)
    {b : ℝ} (h : ∀ B S, rank S = 1 → td (ρ (B+S)) (ρ B) ≤ b) :
    ∃ B, td (ρ (B+T.toLinearMap)) (ρ B)^2 ≤ ratio k*(2*b) := by
  have he : Short (lift ∘ ρ) (2*b) :=
    fun B S r => (estimates _ _).2.trans (by gcongr; exact h B S r)
  obtain ⟨B,hB⟩ := invertible_direction T he
  exact ⟨B,(pow_le_pow_left₀ (nonneg _ _) (estimates _ _).1 _).trans hB⟩
open ArithmeticProofFramework
variable {A : ArithmeticGaussianGeometry} {a : Point A} {δ τ ε : ℝ} {k : ℕ}

/-- The dimension, code and shift may all be chosen after the threshold for k. -/
theorem any_dimension (q : Chart a δ k) (T : Vec k ≃ₗ[Bit] Vec k)
    (hε : 0 < ε) (hτ : 0 < τ) (hk : 2*δ^2/τ^2 < k)
    (ρ : Mat k → State ι)
    (hf : ∀ B D, dist (q.point B) (q.point D) < τ → td (ρ B) (ρ D) ≤ ε^2/8) :
    ∃ B, td (ρ (B+T.toLinearMap)) (ρ B) < ε := by
  have kp : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) hk
  have he : ∀ B S, rank S = 1 → td (ρ (B+S)) (ρ B) ≤ ε^2/8 := by
    intro B S hs
    apply hf
    apply (sq_lt_sq₀ dist_nonneg hτ.le).mp
    rw [q.step B S hs]
    apply (div_lt_iff₀ kp).mpr
    rw [mul_comm (τ^2)]
    exact (div_lt_iff₀ (by positivity)).mp hk
  obtain ⟨B,hB⟩ := finite_collapse T ρ he
  refine ⟨B,(sq_lt_sq₀ (nonneg _ _) hε.le).mp (lt_of_le_of_lt hB ?_)⟩
  have h := mul_lt_mul_of_pos_right (ratio_lt k) (show 0 < ε^2 by positivity)
  linarith only [h]

theorem no_decoder {U : Set (Point A)} (hδ : 0 < δ) (h : Metric.sphere a δ ⊆ U)
    (ρ : U → State ι)
    (hf : ∀ b > 0, ∃ t > 0, ∀ x y, dist x y < t → td (ρ x) (ρ y) < b) :
    ¬ (∀ d > 0, ∃ e > 0, ∀ x y, td (ρ x) (ρ y) < e → dist x y < d) := by
  intro hi
  obtain ⟨e,he,he'⟩ := hi δ hδ
  obtain ⟨t,ht,ht'⟩ := hf (e^2/8) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (2*δ^2/t^2)
  have kp : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) hk
  have hp : 0 < k := by exact_mod_cast kp
  obtain ⟨q⟩ := charts a hδ hp
  let T := LinearEquiv.refl Bit (Vec k)
  obtain ⟨B,hB⟩ := any_dimension q T he ht hk (ρ ∘ sample h q)
    (fun _ _ hs => (ht' _ _ hs).le)
  have hd := (sq_lt_sq₀ dist_nonneg hδ.le).mpr (he' _ _ hB)
  change dist (q.point (B+T.toLinearMap)) (q.point B)^2 < _ at hd
  rw [q.matched hp] at hd
  linarith only [hd,sq_nonneg δ]

end LocalHilbert.Quantum
