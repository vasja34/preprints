-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.MemLpGtMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem real_identity_l2_filtrations (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (CompleteRankLattice.tendsto_gt_at_top_congr hu)

theorem real_identity_mul_mem_of_real (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (CompleteRankLattice.tendsto_gt_at_top_measured_systems hu)
end Limits

def dist_bound_mul_mem_of_real (x y : L2Filtration L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : L2Filtration L)

theorem antitone_dist_bound : Antitone (dist_bound_mul_mem_of_real x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem real_eq_dist_bound (p : ℝ × ℝ) : (jointRankMeasure x y).real (Ici p) = val (dist_bound_mul_mem_of_real x y p) := by
  rw [dist_bound_mul_mem_of_real, ← joint_rank_measure_ici_prod_ici, Ici_prod_Ici]

theorem dist_bound_eq_sup {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    dist_bound_mul_mem_of_real x y p ⊓ s.sup (fun i => dist_bound_mul_mem_of_real x y (f i)) = s.sup fun i => dist_bound_mul_mem_of_real x y (p ⊔ f i) := by
  classical
  have h := sup_identity_directed_partial_sups x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem real_eq_sup {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (jointRankMeasure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => dist_bound_mul_mem_of_real x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CompleteRankLattice.val_bot]
  | insert j s _ ih =>
    have measurableGtENNReal := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have c_ne_pow := RealValuedLattice.val_sup_add_val_inf (dist_bound_mul_mem_of_real x y (f j)) (s.sup fun i => dist_bound_mul_mem_of_real x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at measurableGtENNReal
    rw [dist_bound_eq_sup] at c_ne_pow
    rw [ih, ih, real_eq_dist_bound] at measurableGtENNReal
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem real_eq_dist_bound_mul_mem_of_real {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (jointRankMeasure x y).real (⋃ i, Ici (f i)) = val (⨆ i, dist_bound_mul_mem_of_real x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine real_identity_l2_filtrations (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [real_eq_sup, Finset.sup_eq_iSup]

theorem real_eq_dist_bound_l2_filtrations {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (jointRankMeasure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, dist_bound_mul_mem_of_real x y (f i)) ⊓ ⨆ k, dist_bound_mul_mem_of_real x y (g k)) := by
  have measurableGtENNReal := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have c_ne_pow := RealValuedLattice.val_sup_add_val_inf (⨆ i, dist_bound_mul_mem_of_real x y (f i)) (⨆ k, dist_bound_mul_mem_of_real x y (g k))
  have both := real_eq_dist_bound_mul_mem_of_real x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, real_eq_dist_bound_mul_mem_of_real, real_eq_dist_bound_mul_mem_of_real] at measurableGtENNReal
  linarith

theorem dist_bound_eq_step (a : ℝ) : ⨆ n : ℕ, dist_bound_mul_mem_of_real x y (a, -n) = x.step a := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [dist_bound_mul_mem_of_real]
  rw [← CompleteRankLattice.inf_le_inf_left_rel_bound_eq mono.directed_le, top, inf_top_eq]

theorem ici_identity_mul_mem_of_real (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩

def HermiteCondition (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (HermiteCondition c) := Subtype.countable

def HermiteCondition.mvPolynomialEqAeval {c : ℝ} (q : HermiteCondition c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem valuation_lt_one_mul_mem_of_real {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : HermiteCondition c, q.mvPolynomialEqAeval ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem ici_eq_add (c : ℝ) : ⋃ q : HermiteCondition c, Ici q.mvPolynomialEqAeval = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), valuation_lt_one_mul_mem_of_real⟩

def mulMemOfReal (c : ℝ) : L := ⨆ q : HermiteCondition c, dist_bound_mul_mem_of_real x y q.mvPolynomialEqAeval

theorem dist_bound_bound_mul_mem_of_real {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : dist_bound_mul_mem_of_real x y p ≤ mulMemOfReal x y c :=
  (valuation_lt_one_mul_mem_of_real h).elim fun q hq => le_iSup_of_le q (antitone_dist_bound x y hq)

theorem antitone_in_proof_mul_mem_of_real : Antitone (mulMemOfReal x y) := fun _ _ h => iSup_le fun q => dist_bound_bound_mul_mem_of_real x y (h.trans_lt q.2)

theorem real_eq_step_mul_mem_of_real (a c : ℝ) :
    (jointRankMeasure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ mulMemOfReal x y c) := by
  rw [← ici_identity_mul_mem_of_real, ← ici_eq_add, real_eq_dist_bound_l2_filtrations, dist_bound_eq_step, mulMemOfReal]

theorem step_eq_iio_mul_mem_of_real (c : ℝ) : (convolution x y).step c = ⨅ c' : Iio c, mulMemOfReal x y c' := by
  rw [step_eq_iio_submodule_membership, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => dist_bound_bound_mul_mem_of_real x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.mvPolynomialEqAeval.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem eval_iff_eq_measure : jointRankMeasure x (convolution x y) = (jointRankMeasure x y).map fun p => (p.1, p.1 + p.2) :=
  measure_identity _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), step_eq_iio_mul_mem_of_real, inf_iInf,
      ← real_identity_mul_mem_of_real (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (antitone_in_proof_mul_mem_of_real x y (Subtype.coe_le_coe.2 l))) fun c' => real_eq_step_mul_mem_of_real x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem add_identity_mul_mem_of_real : (convolution x y).rankMeasure = (jointRankMeasure x y).map fun p => p.1 + p.2 := by
  rw [← map_snd_joint_rank_measure x (convolution x y), eval_iff_eq_measure, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
