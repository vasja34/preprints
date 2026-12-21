-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.Isometry
public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace L2Point
open ShiftLattice RealValuedLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

theorem value_nonneg_det_gt_from_blocks (F G : L2Point L) (r : ℝ) : 0 ≤ shiftedRelativeRank F G r := rel_nonneg ..

theorem antitone_in_proof_det_gt_from_blocks (F G : L2Point L) : Antitone (shiftedRelativeRank F G) := fun _ _ h => rel_bound _ (G.monotone_gt_shift h)

theorem dist_eq_submodule (F G : L2Point L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (shiftedRelativeRank F G r + shiftedRelativeRank G F r) := by
  rw [dist_eq_ioi, Real.sq_sqrt]
  exact mul_nonneg two_pos.le (integral_nonneg fun r => add_nonneg (value_nonneg_det_gt_from_blocks ..) (value_nonneg_det_gt_from_blocks ..))

theorem monotone_gt_shift_submodule_eq_top {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftLattice.shift s a) :
    Monotone fun s => ShiftLattice.shift s a := fun s t h => by
  have := (ShiftLattice.shift s).monotone (ha (t - s) (sub_nonneg.2 h))
  rwa [← shift_add, add_sub_cancel] at this

theorem integrable_on_gt_rel_submodule_eq_top (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftLattice.shift s a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (ShiftLattice.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ShiftLattice.shift r a)) (Ioi 0) := by
  have anti : Antitone fun r => rel x (ShiftLattice.shift r a) := fun _ _ h => rel_bound _ (monotone_gt_shift_submodule_eq_top ha h)
  exact Integrable.mono' hf anti.measurable.aestronglyMeasurable
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (rel_nonneg ..)]; exact h r)

theorem shift_bound (F G : L2Point L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊓ G.pt ≤ ShiftLattice.shift s (F.pt ⊓ G.pt) := by
  rw [OrderIso.map_inf]; exact inf_le_inf (F.chain s hs) (G.chain s hs)

theorem shift_bound_submodule_eq_top (F G : L2Point L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊔ G.pt ≤ ShiftLattice.shift s (F.pt ⊔ G.pt) := by
  rw [OrderIso.map_sup]; exact sup_le_sup (F.chain s hs) (G.chain s hs)

def degreeOfLeN (F G : L2Point L) : L2Point L where
  pt := F.pt ⊓ G.pt
  chain := shift_bound F G
  integrableOn_rel_pt_shift_base := integrable_on_gt_rel_submodule_eq_top _ base_le_shift F.integrableOn_rel_pt_shift_base fun _ => rel_bound_enn_real inf_le_left _
  integrableOn_rel_base_shift_pt := integrable_on_gt_rel_submodule_eq_top _ (shift_bound F G) (F.integrableOn_rel_base_shift_pt.add G.integrableOn_rel_base_shift_pt) fun _ => by
    rw [OrderIso.map_inf]; exact rel_bound_measured_systems ..

def submoduleEqTop (F G : L2Point L) : L2Point L where
  pt := F.pt ⊔ G.pt
  chain := shift_bound_submodule_eq_top F G
  integrableOn_rel_pt_shift_base := integrable_on_gt_rel_submodule_eq_top _ base_le_shift (F.integrableOn_rel_pt_shift_base.add G.integrableOn_rel_pt_shift_base) fun _ => rel_bound_directed_partial_sups ..
  integrableOn_rel_base_shift_pt := integrable_on_gt_rel_submodule_eq_top _ (shift_bound_submodule_eq_top F G) F.integrableOn_rel_base_shift_pt fun r =>
    rel_bound _ ((ShiftLattice.shift r).monotone le_sup_left)

@[simp] theorem order_iso_eq (F G : L2Point L) : (F.degreeOfLeN G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem order_iso_eq_submodule_eq_top (F G : L2Point L) : (F.submoduleEqTop G).pt = F.pt ⊔ G.pt := rfl

theorem dist_bound_submodule_eq_top (H A B : L2Point L) :
    dist H (A.submoduleEqTop B) ^ 2 + dist H (A.degreeOfLeN B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  have int : ∀ C : L2Point L, IntegrableOn (fun r => shiftedRelativeRank H C r + shiftedRelativeRank C H r) (Ioi 0) :=
    fun C => (integrable_on_ioi H C).add (integrable_on_ioi C H)
  simp only [dist_eq_submodule, ← mul_add]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((int _).add (int _)) ((int _).add (int _)) fun r => ?_) two_pos.le
  have h₁ := add_bound_a_eq_top_l2_filtrations H.pt (ShiftLattice.shift r A.pt) (ShiftLattice.shift r B.pt)
  have h₂ := add_bound_a_eq_top_l2_filtrations (ShiftLattice.shift r H.pt) A.pt B.pt
  have h₃ := val_sup_add_val_inf A.pt B.pt
  simp only [inf_comm (ShiftLattice.shift r H.pt)] at h₂
  simp only [shiftedRelativeRank, rel, order_iso_eq_submodule_eq_top, order_iso_eq, OrderIso.map_inf, OrderIso.map_sup]
  linarith

theorem rel_le_rank (F : L2Point L) (s t : ℝ) :
    rel (ShiftLattice.shift s F.pt) (ShiftLattice.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · rw [rel_eq_zero (F.monotone_gt_shift h)]; exact mul_nonneg (abs_nonneg _) rank_nonneg
  · rw [rel, inf_eq_right.2 (F.monotone_gt_shift h), val_shift, val_shift, abs_of_nonneg (sub_nonneg.2 h)]
    exact le_of_eq (by ring)

theorem dist_le_rank_submodule_eq_top (F G : L2Point L) (s t : ℝ) :
    dist ((F.shift s).degreeOfLeN G) ((F.shift t).degreeOfLeN G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ, ((F.shift s).degreeOfLeN G).pt ≤ ShiftLattice.shift |s - t| ((F.shift t).degreeOfLeN G).pt := fun s t => by
    simp only [order_iso_eq, shift_identity_lub_dir, OrderIso.map_inf, ← shift_add]
    exact inf_le_inf (F.monotone_gt_shift (by linarith [le_abs_self (s - t)])) (G.chain _ (abs_nonneg _))
  exact dist_le_rank (abs_nonneg _) (key s t) (by rw [abs_sub_comm]; exact key t s)

theorem continuous_gt_shift (F G : L2Point L) : Continuous fun s => (F.shift s).degreeOfLeN G :=
  (LipschitzWith.of_dist_le' (K := √(rank L)) fun s t => by
    rw [Real.dist_eq, mul_comm]; exact dist_le_rank_submodule_eq_top F G s t).continuous

theorem tendsto_gt_shift (F G : L2Point L) : Tendsto (fun s => (F.shift s).degreeOfLeN G) atTop (𝓝 G) := by
  have sq : ∀ s, dist ((F.shift s).degreeOfLeN G) G ^ 2 = 2 * ∫ r in Ioi s, shiftedRelativeRank G F r := fun s => by
    have e : EqOn (fun r => shiftedRelativeRank ((F.shift s).degreeOfLeN G) G r + shiftedRelativeRank G ((F.shift s).degreeOfLeN G) r) (fun r => shiftedRelativeRank G F (r + s))
        (Ioi 0) := fun r hr => by
      have le := G.chain r (le_of_lt hr)
      simp only [shiftedRelativeRank, order_iso_eq, shift_identity_lub_dir, OrderIso.map_inf, ← shift_add]
      rw [rel_eq_zero (inf_le_right.trans le), zero_add, rel, rel, inf_left_comm, inf_eq_left.2 le, inf_comm]
    have move := (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (measurableEmbedding_addRight s) (shiftedRelativeRank G F) (Ioi s)
    rw [preimage_add_const_Ioi, sub_self] at move
    rw [dist_eq_submodule, setIntegral_congr_fun measurableSet_Ioi e, move]
  have lim := ((tendsto_integral_Ioi_zero (f := shiftedRelativeRank G F) (μ := volume) tendsto_id).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.2 (lim.congr fun s => by rw [id, ← sq, Real.sqrt_sq dist_nonneg])

end L2Point
end ArithmeticProofFramework
