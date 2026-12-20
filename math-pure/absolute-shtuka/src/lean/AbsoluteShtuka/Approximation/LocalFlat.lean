module

public import AbsoluteShtuka.Realization.OmegaPrime

@[expose] public section

/- Countable comonotone charts, without assuming completeness of the marked image. -/
noncomputable section
namespace AbsoluteShtuka.Approximation
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
set_option maxHeartbeats 1200000
abbrev Block := Finset MixedAlphabetIndex
abbrev PathData := PartitionPath MixedAlphabetIndex
def Marked {K : Type} [Field K] (A : GaussianGeometry K) (z : A.M.F) :=
  ∃ I, ∃ x : PathData, x.IsFiltrationOn I ∧ A.F x = z
abbrev Sample (I : Block) := (i : I) → Fin (CoordinateAlphabet.size i.val)
abbrev Tables (I : Block) := Set (Sample I → Sample I → Prop)
abbrev Label := Σ I : Block, Tables I
theorem count_charts : Countable Label := by
  let : Countable MixedAlphabetIndex := inferInstanceAs (Countable (ℕ × ℕ))
  let : ∀ I : Block, Countable (Tables I) := fun _ => by
    infer_instance
  unfold Label
  infer_instance
def restrictObs (I : Block) (Y : SamplePartition MixedAlphabetIndex) (a b : Sample I) : Prop :=
  Y (extendByZero I a) (extendByZero I b)
def tables (I : Block) (x : PathData) : Tables I :=
  Set.range fun t => restrictObs I (x.restrict I t)

theorem recover_obs {I : Block} {Y : SamplePartition MixedAlphabetIndex} (h : coordinatePartition I ≤ Y)
    (a b : SampleSpace MixedAlphabetIndex) :
    Y a b ↔ restrictObs I Y (fun n => a n) (fun n => b n) := by
  have e (c : SampleSpace MixedAlphabetIndex) : Y c (extendByZero I (fun n => c n)) :=
    h (ElimCondition.valuation_bound_iff.mpr (fun n hn => by simp [extendByZero,hn]))
  exact ⟨fun f => Y.iseqv.trans (Y.iseqv.symm (e a)) (Y.iseqv.trans f (e b)),
    fun f => Y.iseqv.trans (e a) (Y.iseqv.trans f (Y.iseqv.symm (e b)))⟩

theorem compatible {I : Block} {x y : PathData} (hx : x.IsFiltrationOn I)
    (hy : y.IsFiltrationOn I) (e : tables I x = tables I y) : PartitionPath.OnCommonChain I x y := by
  refine ⟨hx,hy,fun s t => ?_⟩
  have m : restrictObs I (y.restrict I t) ∈ tables I x := e.symm ▸ Set.mem_range_self t
  obtain ⟨u,hu⟩ := m
  change restrictObs I (x.restrict I u) = restrictObs I (y.restrict I t) at hu
  have f : x.restrict I u = y.restrict I t := by
    apply Setoid.ext
    intro a b
    rw [recover_obs (I:=I) (Y:=x.restrict I u) le_sup_right,
        recover_obs (I:=I) (Y:=y.restrict I t) le_sup_right,hu]
  rw [← f]
  exact (le_total s u).imp (fun h => mono_sup_I (hx.mono h))
    (fun h => mono_sup_I (hx.mono h))
where
  mono_sup_I {a b : SamplePartition MixedAlphabetIndex} (h : a ≤ b) : a ⊔ coordinatePartition I ≤ b ⊔ coordinatePartition I :=
    sup_le_sup h le_rfl

variable {K : Type} [Field K] (A : GaussianGeometry K)
def chart (l : Label) : Set A.M.F :=
  {z | ∃ x : PathData, x.IsFiltrationOn l.1 ∧ tables l.1 x = l.2 ∧ A.F x = z}

theorem cover_iff (z : A.M.F) : Marked A z ↔ ∃ l : Label, z ∈ chart A l := by
  constructor
  · rintro ⟨I,x,hx,rfl⟩
    exact ⟨⟨I,tables I x⟩,x,hx,rfl,rfl⟩
  · rintro ⟨l,x,hx,_,e⟩
    exact ⟨l.1,x,hx,e⟩

theorem chart_metric {I : Block} {x y : PathData} (hx : x.IsFiltrationOn I)
    (hy : y.IsFiltrationOn I) (e : tables I x = tables I y) :
    conePairing (A.F x) (A.F y) = PartitionPath.entropyProfilePairing I x y ∧
    dist (A.F x) (A.F y) = PartitionPath.entropyProfileDist I x y := by
  have h := compatible hx hy e
  exact ⟨A.matrix_identity_gaussian_geometry h,((HasGaussianChainLaw.algebra_map_map_ring_hom A.mass aeval_iff_imp_map A.chain).2.2 I x y
    ⟨I,hx⟩ ⟨I,hy⟩ h).2.1⟩

#print axioms count_charts
#print axioms recover_obs
#print axioms compatible
#print axioms cover_iff
#print axioms chart_metric
end AbsoluteShtuka.Approximation
