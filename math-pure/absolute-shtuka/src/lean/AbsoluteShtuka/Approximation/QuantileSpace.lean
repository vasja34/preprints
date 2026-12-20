module

public import AbsoluteShtuka.Approximation.LocalFlat
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ConeAckMembershipNe

@[expose] public section

/- Separability of the marked image. Equal chart codes give exact isometries into L². -/
noncomputable section
namespace AbsoluteShtuka.Approximation
open ArithmeticProofFramework ArithmeticProofFramework.RenamingLeBotIffTheory MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1500000
def zone (I : Block) := volume.restrict (Set.Ioc (0:ℝ) (partitionEntropy I (coordinatePartition I)))

theorem square_integrable {I : Block} {x : PathData} (h : x.IsFiltrationOn I) :
    MemLp (x.entropyQuantile I) 2 (zone I) := by
  have g := valuation_bound_cone_ack_membership_ne h
  apply (memLp_two_iff_integrable_sq (f:=x.entropyQuantile I) (μ:=zone I)
    g.a_e_measurable_s_sup.aestronglyMeasurable).mpr
  simp only [pow_two]
  exact g.integrable_on_gt_s_sup g

def quant {I : Block} {x : PathData} (h : x.IsFiltrationOn I) : Lp ℝ 2 (zone I) :=
  (square_integrable h).toLp (x.entropyQuantile I)

theorem quant_dist {I : Block} {x y : PathData} (hx : x.IsFiltrationOn I) (hy : y.IsFiltrationOn I) :
    dist (quant hx) (quant hy) = PartitionPath.entropyProfileDist I x y := by
  let v := quant hx - quant hy
  have k : ‖v‖^2 = ∫ r, (x.entropyQuantile I r - y.entropyQuantile I r)^2 ∂zone I := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    have e : v =ᵐ[zone I] (x.entropyQuantile I - y.entropyQuantile I) := by
      dsimp only [v,quant]
      rw [← MemLp.toLp_sub]
      exact MemLp.coeFn_toLp _
    filter_upwards [e] with r hr
    rw [hr,Real.inner_apply,Pi.sub_apply,pow_two]
  rw [PartitionPath.entropyProfileDist,intervalIntegral.integral_of_le (partition_entropy_nonneg _ _)]
  change dist _ _ = Real.sqrt (∫ r, (x.entropyQuantile I r - y.entropyQuantile I r)^2 ∂zone I)
  rw [← k,Real.sqrt_sq (norm_nonneg _),dist_eq_norm]

variable {F : Type} [Field F] (A : GaussianGeometry F)

theorem chart_isometry (l : Label) : ∃ f : chart A l → Lp ℝ 2 (zone l.1), Isometry f := by
  have hh (u : chart A l) : ∃ x : PathData, x.IsFiltrationOn l.1 ∧ tables l.1 x = l.2 ∧ A.F x = u.val :=
    u.property
  choose x hx using hh
  refine ⟨fun u => quant (hx u).1, Isometry.of_dist_eq (fun u v => ?_)⟩
  rw [quant_dist,Subtype.dist_eq,← (hx u).2.2,← (hx v).2.2,
      (chart_metric A (hx u).1 (hx v).1 ((hx u).2.1.trans (hx v).2.1.symm)).2]

theorem marked_separable : TopologicalSpace.IsSeparable {z | Marked A z} := by
  let : Countable Label := count_charts
  have g (l : Label) : TopologicalSpace.IsSeparable (chart A l) := by
    obtain ⟨f,hf⟩ := chart_isometry A l
    let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    unfold zone at f hf
    have := hf.isEmbedding.isInducing.secondCountableTopology
    exact TopologicalSpace.IsSeparable.of_subtype _
  exact (TopologicalSpace.IsSeparable.iUnion g).mono (fun z h =>
    Set.mem_iUnion.mpr ((cover_iff A z).mp h))

#print axioms square_integrable
#print axioms quant_dist
#print axioms chart_isometry
#print axioms marked_separable
end AbsoluteShtuka.Approximation
