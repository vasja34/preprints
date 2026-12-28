module

public import PathFactorization.Floor

/-! Quantitative separation in the original alphabet and a price gap even with
unbounded finite auxiliaries. The finite incidence data are explicit inputs. -/
@[expose] public section
noncomputable section
namespace PathFactorization.Mask
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open Filter Topology
open scoped NNReal Classical

variable {I : Support} {B : GaussianGeometry ℚ} {H : Three B.M.F}
  {k : ℝ} {G : Moves I} {X : B.M.F}

/-- Coordinates, actions, and the two possible shapes on the original alphabet.
The data require neither separation nor an optimizer among marked paths. -/
structure Experiment (B : GaussianGeometry ℚ) (I : Support) (H : Three B.M.F) (k : ℝ) where
  eight : letters I = 8
  unit : ∀ i, radius (list H i) = 1
  supported : ∀ i, list H i ∈ original B I
  X : B.M.F
  entropy : radius X ^ 2 = 3
  pair : radius (H.p ⊞₂ H.q)^2 = 2
  third : radius H.d ^ 2 = h
  covariance : conePairing (H.p ⊞₂ H.q) H.d = k
  pos : 0 ≤ k
  top : k ≤ 1/2
  plane : Plane H k
  reveal : Reveal plane
  erase : Erase plane
  moves : Moves I
  action : Symmetry B moves (list H)
  sameRevealBlock : reveal.X = X
  sameErasureBlock : erase.X = X
  fullAxis : plane.z 1 1 = X
  pairAxis : plane.z 1 0 = H.p ⊞₂ H.q
  invariantAxes : ∀ a b, 0 ≤ b → b ≤ a →
    ∃ c : Codes I, Fixed moves c ∧ draw B I c = plane.z a b
  shapes : ∀ c : Codes I, Fixed moves c → Layers H k X (draw B I c)

theorem invariant_minimum (M : Experiment B I H k) :
    IsLeast {s | ∃ c : Codes I, Fixed M.moves c ∧ Demand H (draw B I c) ∧
      radius (draw B I c)^2 = s} (base k) := by
  have hx := point_bounds M.pos M.top
  have hb : 0 ≤ point k := by linarith [hx.1]
  have ha : point k ≤ 1 := by linarith [hx.2]
  obtain ⟨c,hc,he⟩ := M.invariantAxes 1 (point k) hb ha
  refine ⟨⟨c,hc,?_,?_⟩,?_⟩
  · rw [he,Demand,M.plane.first _ _ hb ha,M.plane.second _ _ hb ha,
      M.plane.third _ _ hb ha,mul_one,point_identity M.top]
    exact ⟨le_rfl,le_rfl,le_rfl⟩
  · rw [he,M.plane.norm _ _ hb ha,base,one_pow,mul_one]
  rintro _ ⟨s,hf,hd,rfl⟩
  exact layer_floor M.pos M.top M.entropy (M.shapes _ hf) hd

theorem separation (D : LocalTables B I) (M : Experiment B I H k)
    (hd : 0 < depth (list H)) (hc : cost (depth (list H)) < base k-saving) :
    ∀ w ∈ original B I, saving/1536 ≤ dist (direction (list H)) w := by
  intro w hw
  rw [← image_draw B I] at hw
  obtain ⟨c,rfl⟩ := hw
  have he := near_symmetric M.action D M.eight hd c
  let z := draw B I (envelope M.moves c)
  let u := direction (list H)
  let r := dist u (draw B I c)
  change dist u z ≤ 64*r at he
  change saving/1536 ≤ r
  by_contra! hh
  have ht : dist u z < 1 := by unfold saving at hh; linarith
  let A := {y | Layers H k M.X y}
  have ha : Conic A := fun _ hy a _ => scale_layers hy a
  have hz : z ∈ A := M.shapes _ (max_fixed M.moves c)
  obtain ⟨y,⟨hy,hy'⟩,hn⟩ := normalize_near ha (unit_direction _ hd) hz ht
  have hq : clears (list H) y (depth (list H)-128*r) := by
    intro i
    have hm := matrix_le_dist (list H i) u y
    rw [M.unit,one_mul,matrix_identity _ u,matrix_identity _ y] at hm
    have hi : depth (list H) ≤ conePairing u (list H i) := direction_clears _ hd i
    change dist u y ≤ 2 * dist u z at hn
    linarith
  have hu := layer_ceiling M.pos M.top M.entropy hy hy' hq
  linarith [reciprocal_gap hd hc (base_bound M.pos M.top)]

theorem gap_numeric {R L : ℝ} (hr : 1 ≤ R) (hl : 0 < L) (hu : L ≤ 20) :
    1/(10:ℝ)^27 < R * (saving/1536/L)^2 := by
  have hs : 0 < saving := by unfold saving; norm_num
  have he := pow_le_pow_left₀ (show 0 ≤ saving/1536/20 by positivity)
    (div_le_div_of_nonneg_left (show 0 ≤ saving/1536 by positivity) hl hu) 2
  refine lt_of_lt_of_le ?_ (he.trans (le_mul_of_one_le_left (sq_nonneg _) hr))
  unfold saving
  norm_num

variable {L : Type*} [CompleteRankLattice L] {ι : Type*} [Nonempty ι]
  {v : ι → L2Filtration L} {A : Set (L2Filtration L)}

theorem normalize_score (hl : Conic A) {z : L2Filtration L}
    (hz : z ∈ A) (ha : clears v z 1) :
    Viable v A ∧ cost (common v A) ≤ radius z ^ 2 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hp := (ha i).trans ((le_abs_self _).trans (matrix_le_mul z (v i)))
  have h₁ := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (value_nonneg _)
  let t := (radius z).toNNReal⁻¹
  have ht : (t:ℝ) = (radius z)⁻¹ := by simp [t,Real.coe_toNNReal _ h₁.le]
  have hn : 0 < t := inv_pos.mpr (Real.toNNReal_pos.mpr h₁)
  have hs : (t:ℝ) ∈ scores v A := by
    refine ⟨t • z,hl z hz t hn,?_,fun j => ?_⟩
    · rw [valuation_identity_distance_under_scaling,ht,inv_mul_cancel₀ h₁.ne']
    rw [matrix_identity_ideal_ind_rename_bind_data]
    exact le_mul_of_one_le_right t.coe_nonneg (ha j)
  have he : Viable v A := ⟨_,NNReal.coe_pos.mpr hn,hs⟩
  obtain ⟨hc,hu,_⟩ := positive_supremum he
  have hm := (cost_order (NNReal.coe_pos.mpr hn) hu).mpr (hc.1 hs)
  rw [ht] at hm
  refine ⟨he,hm.trans_eq ?_⟩
  rw [cost,inv_pow,one_div,inv_inv]

theorem viable_bound (M : Experiment B I H k) :
    Viable (list H) (allMarks B) ∧ cost (common (list H) (allMarks B)) ≤ base k := by
  have hx := point_bounds M.pos M.top
  have hb : 0 ≤ point k := by linarith [hx.1]
  have ha : point k ≤ 1 := by linarith [hx.2]
  have hn := M.plane.norm 1 (point k) hb ha
  have hi : Demand H (M.plane.z 1 (point k)) := by
    rw [Demand,M.plane.first _ _ hb ha,M.plane.second _ _ hb ha,
      M.plane.third _ _ hb ha,mul_one,point_identity M.top]
    exact ⟨le_rfl,le_rfl,le_rfl⟩
  have he : Conic (allMarks B) := by
    rintro _ ⟨x,hx,rfl⟩ t ht
    obtain ⟨J,hJ⟩ := hx
    exact original_included B J (original_cone B J _ ⟨_,hJ,rfl⟩ t ht)
  have hm : M.plane.z 1 (point k) ∈ original B I := by
    rw [← image_draw B I]
    obtain ⟨c,_,hh⟩ := M.invariantAxes _ _ hb ha
    exact ⟨c,hh⟩
  have hf := normalize_score he (original_included B I hm)
    ((demand_iff _ _).mp hi)
  rw [hn,one_pow,mul_one] at hf
  exact hf

theorem delayed_face (S : ArithmeticGaussianGeometry) {T : Three S.M.F}
    (D : TransportLaw (rational S)) (M : Experiment (rational S) I T k) :
    Tendsto (fun t => rate (mass (list T) t) t) atTop (𝓝 (cost (depth (list T)))) ∧
    4/3 < cost (depth (list T)) - 1 ∧
    1/(10:ℝ)^27 < birth (common (list T) (allMarks (rational S))) -
      (cost (depth (list T))-1) ∧
    birth (common (list T) (allMarks (rational S))) ≤ 5/3 := by
  obtain ⟨z,hz,him⟩ := finite_improvement M.pos M.top M.reveal M.erase
  obtain ⟨hd,hu⟩ := price_upper hz
  have hs := separation (local_tables _ D I) M hd (hu.trans_lt him)
  obtain ⟨ha,hb⟩ := viable_bound M
  obtain ⟨hc,hp,_⟩ := positive_supremum ha
  have ht := attenuation (actual_block _ D I) M.supported hc hd
    (by unfold saving; norm_num : 0 ≤ saving/1536) hs
  have hq := price_lower (H:=T) rfl M.pair M.third (M.covariance.trans_le M.top) hd
  have hg := quadratic_cost hp hd (sq_nonneg _) ht
  rw [M.eight] at hg
  refine ⟨event_cost S M.supported M.unit hd,by linarith,
    (gap_numeric (by linarith) (loss_factor_pos 8) constants_eight.2).trans_le hg,?_⟩
  unfold birth
  linarith [base_bound M.pos M.top]

end PathFactorization.Mask
