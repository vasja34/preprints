module

public import LocalHilbert.Local
public import LocalHilbert.Cuts

/-! Both conclusions use the same point, scale and arithmetic witness. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical
variable (A : ArithmeticGaussianGeometry)

abbrev M := Point AbsoluteShtuka.witness

variable {A} {δ R : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem same_ball (a : Point A) (hδ : 0 < δ) (hr : δ < R) :
    (∀ n, ∃ i : EuclideanSpace ℝ (Fin n) → Point A,
      Isometry i ∧ i 0 = a ∧ Set.MapsTo i (Metric.ball 0 R) (Metric.ball a R)) ∧
    (∀ k > 0, ∃ q : Chart a δ k, ∀ B, q.point B ∈ Metric.ball a R) ∧
    (∀ f : Metric.sphere a δ → H, ¬IsUniformEmbedding f) ∧
    (∀ f : Metric.ball a R → H, ¬IsUniformEmbedding f) := by
  refine ⟨patch a R,fun k hk => ?_,no_embedding hδ (Set.Subset.rfl),?_⟩
  · obtain ⟨q⟩ := charts a hδ hk
    exact ⟨q,fun B => Metric.sphere_subset_ball hr (Metric.mem_sphere.mpr (q.sphere B))⟩
  · exact no_embedding hδ (Metric.sphere_subset_ball hr)

theorem shtuka (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    AbsoluteShtuka.Laws.Arithmetic (AbsoluteShtuka.Laws.forget AbsoluteShtuka.witness) ∧
    AbsoluteShtuka.ImageRanks AbsoluteShtuka.witness ∧ Nonempty M ∧
    (∀ U : Set M, IsOpen U → U.Nonempty → ∀ f : U → H, ¬IsUniformEmbedding f) ∧
    (∀ p : Nat.Primes, ∀ x y : M,
      intrinsic AbsoluteShtuka.witness p x.val y.val = dist x y) :=
  ⟨AbsoluteShtuka.arithmetic,AbsoluteShtuka.image_ranks,inhabited_point _,
    fun _ hu hn => open_obstruction hu hn,fun p x y => intrinsic_eq _ p x.val y.val⟩

theorem dense_extension {Y : Type*} [MetricSpace Y] {i : Point A → Y}
    (hi : Isometry i) (hd : DenseRange i) {V : Set Y} (hv : IsOpen V)
    (hn : V.Nonempty) (f : V → H) : ¬IsUniformEmbedding f := by
  obtain ⟨x,hx⟩ := hd.exists_mem_open hv hn
  let U := i ⁻¹' V
  let g : U → V := fun a => ⟨i a.val,a.property⟩
  have hg : Isometry g := isometry_iff_dist_eq.mpr fun a b => hi.dist_eq a.val b.val
  exact fun he => open_obstruction (hv.preimage hi.continuous) ⟨x,hx⟩ (f ∘ g)
    (he.comp hg.isUniformEmbedding)

end LocalHilbert
