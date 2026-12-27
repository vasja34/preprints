module

public import LocalHilbert.Sphere
public import LocalHilbert.Tail

/-! Uniform collapse on every sphere. The set may itself be a sphere. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical
variable (A : ArithmeticGaussianGeometry)
variable {A} {a : Point A} {U : Set (Point A)} {δ τ ε : ℝ} {k : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def sample (h : Metric.sphere a δ ⊆ U) (q : Chart a δ k) (B : Mat k) : U :=
  ⟨q.point B, h (Metric.mem_sphere.mpr (q.sphere B))⟩

omit [InnerProductSpace ℝ H] in
theorem scale_control (h : Metric.sphere a δ ⊆ U) {f : U → H} (hτ : 0 < τ)
    (hε : 0 < ε) (modulus : ∀ x y, dist x y < τ → dist (f x) (f y) < ε)
    (hk : 2*δ^2/τ^2 < k) (q : Chart a δ k) : Short (f ∘ sample h q) (ε^2) := by
  have kp : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) hk
  intro B X r
  apply le_of_lt
  apply (sq_lt_sq₀ dist_nonneg hε.le).mpr
  apply modulus
  apply (sq_lt_sq₀ dist_nonneg hτ.le).mp
  change dist (q.point (B+X)) (q.point B)^2 < _
  rw [q.step B X r]
  apply (div_lt_iff₀ kp).mpr
  rw [mul_comm (τ^2)]
  exact (div_lt_iff₀ (by positivity)).mp hk

omit [InnerProductSpace ℝ H] in
theorem short_eventually (h : Metric.sphere a δ ⊆ U) {f : U → H}
    (hu : UniformContinuous f) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K, ∀ q : Chart a δ k, Short (f ∘ sample h q) (ε^2) := by
  obtain ⟨τ,hτ,hm⟩ := (Metric.uniformContinuous_iff.mp hu) ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (2*δ^2/τ^2)
  have kp : 0 < (K:ℝ) := lt_of_le_of_lt (by positivity) hK
  exact ⟨K,by exact_mod_cast kp,fun _ hk q => scale_control h hτ hε (@hm)
    (hK.trans_le (by exact_mod_cast hk)) q⟩

theorem collapse (h : Metric.sphere a δ ⊆ U) {f : U → H}
    (hu : UniformContinuous f) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K, ∀ q : Chart a δ k, ∀ T : Vec k ≃ₗ[Bit] Vec k,
      ∃ B, dist (f (sample h q (B+T.toLinearMap))) (f (sample h q B)) < ε := by
  obtain ⟨K,hK,hs⟩ := short_eventually h hu (half_pos hε)
  refine ⟨K,hK,fun k hk q T => ?_⟩
  obtain ⟨B,hB⟩ := invertible_direction T (hs k hk q)
  refine ⟨B,(sq_lt_sq₀ dist_nonneg hε.le).mp (lt_of_le_of_lt hB ?_)⟩
  have he := mul_lt_mul_of_pos_right (ratio_lt k) (show 0 < (ε / 2)^2 by positivity)
  linarith only [he]

theorem no_embedding (hδ : 0 < δ) (h : Metric.sphere a δ ⊆ U) (f : U → H) :
    ¬IsUniformEmbedding f := by
  intro he
  obtain ⟨hu,hi⟩ := Metric.isUniformInducing_iff.mp he.isUniformInducing
  obtain ⟨ε,hε,hm⟩ := hi δ hδ
  obtain ⟨k,hk,hc⟩ := collapse h hu hε
  obtain ⟨q⟩ := charts a hδ hk
  let T := LinearEquiv.refl Bit (Vec k)
  obtain ⟨B,hB⟩ := hc k le_rfl q T
  have hd := (sq_lt_sq₀ dist_nonneg hδ.le).mpr (hm hB)
  change dist (q.point (B+T.toLinearMap)) (q.point B)^2 < _ at hd
  rw [q.matched hk] at hd
  linarith only [hd,sq_nonneg δ]

theorem open_obstruction (hu : IsOpen U) (hne : U.Nonempty) (f : U → H) :
    ¬IsUniformEmbedding f := by
  obtain ⟨b,hb⟩ := hne
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hu b hb
  refine no_embedding (a:=b) (half_pos hr) (fun y hy => hs ?_) f
  rw [Metric.mem_ball,Metric.mem_sphere.mp hy]
  exact half_lt_self hr
/-- A uniform bound for the proportion of large image distances, direction by direction. -/
theorem most (h : Metric.sphere a δ ⊆ U) {f : U → H} (hu : UniformContinuous f)
    {α : ℝ} (ha : 0 < α) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K, ∀ q : Chart a δ k, ∀ T : Vec k ≃ₗ[Bit] Vec k,
      ((exceptional (f ∘ sample h q) T.toLinearMap ε).card : ℝ) <
        (Fintype.card (Mat k) : ℝ) * α := by
  obtain ⟨K,hK,hs⟩ := short_eventually h hu (show 0 < Real.sqrt α * ε/2 by positivity)
  refine ⟨K,hK,fun k hk q T => ?_⟩
  apply lt_of_mul_lt_mul_right _ (sq_nonneg ε)
  refine lt_of_le_of_lt (tail T (hs k hk q) hε.le) ?_
  rw [mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt ha.le]
  have he := mul_lt_mul_of_pos_right (ratio_lt k) (show 0 < α*ε^2 by positivity)
  linarith only [he]

end LocalHilbert
