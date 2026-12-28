module

public import PathFactorization.Closure
public import AbsoluteShtuka.Results.Construction

/-! The paper's rank and factorization statements on the same rational system.
Only the entropy comparison uses a law beyond the arithmetic input. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open Filter Topology
open scoped Classical NNReal

variable {ι : Type*} [Nonempty ι] {L : Type*} [CompleteRankLattice L]
  {v : ι → L2Filtration L} {M : Set (L2Filtration L)}

def common (v : ι → L2Filtration L) (M : Set (L2Filtration L)) :=
  sSup (scores v M)

def Viable (v : ι → L2Filtration L) (M : Set (L2Filtration L)) : Prop :=
  ∃ a > 0, a ∈ scores v M

theorem positive_supremum (h : Viable v M) :
    IsLUB (scores v M) (common v M) ∧ 0 < common v M ∧ 0 < depth v := by
  obtain ⟨a,ha,h⟩ := h
  have hb : IsLUB (scores v M) (common v M) := by
    refine isLUB_csSup ⟨a,h⟩ ⟨depth v,?_⟩
    rintro _ ⟨z,_,hz,hc⟩
    exact ambient_bound v hz hc
  have hp := ha.trans_le (hb.1 h)
  exact ⟨hb,hp,hp.trans_le (score_ceiling v hb)⟩

theorem original_cone (B : GaussianGeometry ℚ) (I : Support) : Conic (original B I) := by
  rintro _ ⟨x,hx,rfl⟩ a ha
  exact ⟨_,hx.dilate_of_pos (NNReal.coe_pos.mpr ha),B.scale a x ha.ne' ⟨_,hx⟩⟩

variable [Fintype ι] (A : ArithmeticGaussianGeometry)
abbrev rational := A.toGaussianGeometry
variable {I : Support} {f : ι → A.M.F}

theorem event_cost (hf : ∀ i, f i ∈ original (rational A) I)
    (hu : ∀ i, radius (f i) = 1) (hd : 0 < depth f) :
    Tendsto (fun t => rate (mass f t) t) atTop (𝓝 (cost (depth f))) :=
  exact_rate f (measured_reference _ A.prod hf hu) hd

theorem path_factorization (D : TransportLaw (rational A))
    (hf : ∀ i, f i ∈ original (rational A) I)
    (hu : ∀ i, radius (f i) = 1) (hp : Viable f (allMarks (rational A))) :
    Tendsto (fun t => rate (mass f t) t) atTop (𝓝 (cost (depth f))) ∧
    cost (depth f) - 1 ≤ birth (common f (allMarks (rational A))) ∧
    (birth (common f (allMarks (rational A))) = cost (depth f) - 1 ↔
      direction f ∈ original (rational A) I) := by
  obtain ⟨hc,hs,hd⟩ := positive_supremum hp
  have rateProof := event_cost A hf hu hd
  exact ⟨rateProof,two_clocks f (measured_reference _ A.prod hf hu)
    (actual_block _ D I) hf hc hs rateProof⟩

theorem one_height (D : TransportLaw (rational A))
    (hf : ∀ i, f i ∈ original (rational A) I)
    (hu : ∀ i, radius (f i) = 1) (hp : Viable f (allMarks (rational A)))
    {ε : ℝ} (he : 0 < ε) :
    Nonempty (Net (original (rational A) I) ε) ∧
    ∀ (P : Net (original (rational A) I) ε) (t p l : ℝ) (y : A.M.F → ℝ),
      Measurements f t P p l y →
      (detected P p y → depth f - ε < common f (allMarks (rational A)) ∧
        ∃ z ∈ P.points, dist (direction f) z < ε ∧ p ≤ 2*y z) ∧
      (¬detected P p y → cost (depth f) * (ε/20 / lossFactor (letters I))^2 ≤
        birth (common f (allMarks (rational A))) - (cost (depth f)-1)) ∧
      ((direction f ∈ original (rational A) I ∨
          ∀ z ∈ units (original (rational A) I), ε ≤ dist (direction f) z) →
        (detected P p y ↔ birth (common f (allMarks (rational A))) = cost (depth f)-1)) := by
  refine ⟨finite_probes (compact_units _ _ (local_tables _ D I)) he,?_⟩
  intro P t p l y h
  obtain ⟨hc,hs,hd⟩ := positive_supremum hp
  have H := measured_reference _ A.prod hf hu
  have B := actual_block _ D I
  have G := fun z hz => (from_original _ A.prod hf).2 z (P.member z hz).1
  obtain ⟨g,T,ht⟩ := measurements_trial H hd G h
  refine ⟨fun ha => ⟨accepted_score H B hc hs T (ht.mp ha),?_⟩,
    fun hn => rejected_gap H B hf (original_cone _ I) hc hs T (hn ∘ ht.mpr),
    robust_test H B hf hc hs G h⟩
  obtain ⟨z,hz,ha⟩ := ha
  refine ⟨z,hz,lt_of_not_ge fun hfar => ?_,ha⟩
  have hq := cut_calibration f H hd h.positive h.small h.high
  have hb := threshold_precision h.positive h.small (show 0 < mass f t by
    rw [hq.measured]; exact Real.exp_pos _) h.reference (hq.high.trans hq.left) h.level_error
  have hc' := (probe_bounds H hd h.positive h.small h.high hb
    (P.member _ hz).2 (G z hz)).2 hfar
  have hpos : 0 < mass f t := by rw [hq.measured]; exact Real.exp_pos _
  rw [reading,div_le_iff₀ hpos] at hc'
  linarith [(abs_le.mp h.reference).1,(abs_le.mp (h.rank_error z hz)).2]

abbrev omegaPrime := AbsoluteShtuka.witness

theorem absolute_rate {g : ι → omegaPrime.M.F}
    (hg : ∀ i, g i ∈ original (rational omegaPrime) I)
    (hu : ∀ i, radius (g i) = 1) (hd : 0 < depth g) :
    Tendsto (fun t => rate (mass g t) t) atTop (𝓝 (cost (depth g))) :=
  event_cost omegaPrime hg hu hd

end PathFactorization
