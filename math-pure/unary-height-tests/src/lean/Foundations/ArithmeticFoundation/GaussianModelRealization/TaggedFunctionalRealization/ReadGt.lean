-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.ComapSubmodule
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.IsGLBGtSub

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub PreorderSubMonotoneTagData
variable {C R : Type} {r r' : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_sup_mem_univ_le_read_gt (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem low_bound (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem elim_identity_read_gt (x : Tag C) (a : ι → Tag C) : ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (le_sup_mem_univ_le_read_gt ρ (fun o : Option ι => o.elim x a) none)
    (Finset.sup_le fun i _ => le_sup_mem_univ_le_read_gt ρ (fun o : Option ι => o.elim x a) (some i)))
  rintro (_ | i) -
  exacts [le_sup_left, le_sup_of_le_right (le_sup_mem_univ_le_read_gt ρ a i)]

theorem low_identity_read_gt (x : Tag R) (b : κ → Tag R) : ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b := by
  refine le_antisymm (le_inf (low_bound ρ (fun o : Option κ => o.elim x b) none)
    (Finset.le_inf fun k _ => low_bound ρ (fun o : Option κ => o.elim x b) (some k))) (Finset.le_inf ?_)
  rintro (_ | k) -
  exacts [inf_le_left, inf_le_of_right_le (low_bound ρ b k)]

theorem low_identity_tag_gt (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [high]
theorem low_identity_comap_submodule (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [low]

theorem low_bound_reindex {u u₀ : C} (h : r.TagMatrixCondition u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have le := ENNReal.coe_le_coe.2 (h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c)
  rw [← rel_eq_enn_real_high ρ, ← rel_eq_enn_real_high ρ, elim_identity_read_gt, elim_identity_read_gt, low_identity_tag_gt, sup_idem] at le
  have fin : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ∞ := by
    rw [← low_identity_tag_gt, rel_eq_enn_real_high]; exact ENNReal.coe_ne_top
  rw [← ρ.M.rel_identity, sup_assoc, ρ.M.rel_add (le_sup_right : _ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right,
    ρ.M.rel_identity, ρ.M.rel_identity] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))

theorem tag_is_glb_le {τ t₀ : R} (h : r.TagMatrixConditionTagPreorder τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have le := ENNReal.coe_le_coe.2 (h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c)
  rw [← rel_eq_enn_real_high ρ, ← rel_eq_enn_real_high ρ, low_identity_read_gt, low_identity_read_gt, low_identity_comap_submodule, inf_idem] at le
  have fin : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ∞ := by
    rw [← low_identity_comap_submodule, rel_eq_enn_real_high]; exact ENNReal.coe_ne_top
  rw [inf_comm, rel_identity_comap_submodule_tagged_functional_realization, inf_comm] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (le.trans_eq (add_zero _).symm)))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem rel_distinct_read_gt (x : Tag C) : ρ.M.rel (ρ.U x ⊔ ρ.K k₀) (ρ.K k₀) ≠ ∞ := by
  rw [ρ.M.rel_identity, rel_eq_enn_real_reindex]; exact ENNReal.coe_ne_top

private theorem pderiv_eq_aeval : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧ ρ.M.rel (t.inf id) G ≤ ε :=
  is_glb_gt_sub ρ.M _ (ρ.K k₀) _ ⟨0, le_rfl, rfl⟩ (fun _ ⟨_, _, e⟩ => e ▸ le_sup_right) (rel_distinct_read_gt ρ k₀ _)

theorem is_glb_eq_mul : IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.aevalEqRange k₀ γ c b) := by
  have h := (pderiv_eq_aeval ρ k₀ γ c b).imp fun _ => And.left
  rw [aevalEqRange, dite_eq_left h]
  exact h.choose_spec

theorem le_rfl_zero_mul_le {y : ℝ} (hy : 0 ≤ y) : ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (is_glb_eq_mul ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem trace_eq_zero_matrix_identity {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) : A ≤ ρ.aevalEqRange k₀ γ c b :=
  (is_glb_eq_mul ρ k₀ γ c b).2 fun _ ⟨y, hy, e⟩ => e ▸ h y hy

theorem rel_bound_reindex {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aevalEqRange k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, is_open_mem_target⟩ := pderiv_eq_aeval ρ k₀ γ c b
  obtain ⟨t, ht, le⟩ := is_open_mem_target ε hε
  choose! y hy e using ht
  refine ⟨t.image y, fun _ h => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    exact hy hA
  · rw [(is_glb_eq_mul ρ k₀ γ c b).unique hG]
    exact (ρ.M.rel_bound_enn_real (Finset.le_inf fun A hA => (inf_le (mem_image_of_mem y hA)).trans (e hA).ge) G).trans le

theorem univ_in_proof_reindex {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.aevalEqRange k₀ γ c b ≤ ρ.aevalEqRange k₀ γ c' b' :=
  trace_eq_zero_matrix_identity ρ k₀ γ c' b' fun y hy => (le_rfl_zero_mul_le ρ k₀ γ c b hy).trans <| sup_le_sup_right
    (ρ.monotoneSymm (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, sub_le_sub hc (mul_le_mul_of_nonneg_left hb hy)⟩)) _

theorem rel_eq_enn_real_read_gt (h : r.LocSubmoduleConditionScalarSubmoduleMaps) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) = ENNReal.ofReal ((Real.exp δ - 1) * r.ackMembership k₀ x) := by
  have le : ρ.U x ≤ ρ.U (x.up δ) := ρ.monotoneSymm ⟨rfl, le_add_of_nonneg_right hδ⟩
  have add := ρ.M.rel_add (le_sup_right : ρ.K k₀ ≤ ρ.U x ⊔ ρ.K k₀) (sup_le_sup_right le _)
  rw [ρ.M.rel_identity, ρ.M.rel_identity, rel_eq_enn_real_reindex, rel_eq_enn_real_reindex] at add
  have shift : (r.N (fun _ : Unit => k₀) (fun _ : Unit => x.up δ) 1 : ℝ) = Real.exp δ * r.ackMembership k₀ x :=
    h.col (fun _ : Unit => k₀) (fun _ : Unit => x) 1 δ
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top add.symm, sub_mul, one_mul, ← shift, PreorderMatrixColTagData.ackMembership,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

theorem is_glb_identity (h : r.LocSubmoduleConditionScalarSubmoduleMaps) : IsGLB {A | ∃ b' < b, A = ρ.aevalEqRange k₀ γ c b'} (ρ.aevalEqRange k₀ γ c b) := by
  refine ⟨fun _ ⟨b', hb, e⟩ => e ▸ univ_in_proof_reindex ρ k₀ γ le_rfl hb.le, fun G hG => trace_eq_zero_matrix_identity ρ k₀ γ c b fun y hy => ?_⟩
  let x : Tag C := ⟨γ y, c - y * b⟩
  have lim : Tendsto (fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.ackMembership k₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.ackMembership k₀ x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ρ.M.strict (le_zero_iff.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => ?_)))
  have hη : 0 < η := hη
  rw [← rel_eq_enn_real_read_gt ρ k₀ h x (mul_nonneg hy hη.le)]
  refine ρ.M.rel_bound_enn_real ((hG ⟨b - η, sub_lt_self b hη, rfl⟩).trans ((le_rfl_zero_mul_le ρ k₀ γ c _ hy).trans_eq ?_)) _
  rw [show x.up (y * η) = ⟨γ y, c - y * (b - η)⟩ from Tag.ext rfl (by simp only [Tag.up, x]; ring)]

variable (ρ' : PreorderSubMonotoneTagData r')

theorem basic_empty_gt_read_gt (x : Tag C) :
    SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  have h := SubInfinitePlaceBasicTagCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → _)
    (Matrix.of fun (_ : Unit) _ => 1) 0 (1 : Matrix Unit Unit ℚ)
  simpa [matrix_eq_univ, top_identity_comap_submodule_eq_direct_sum, n_identity, low_identity_comap_submodule] using h

theorem inf_gt_read_gt {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) : SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton y => simpa only [inf_singleton] using basic_empty_gt_read_gt ρ k₀ ρ' (x y)
  | cons y Y hy _ ih => simpa only [inf_cons] using (basic_empty_gt_read_gt ρ k₀ ρ' (x y)).inf ih

private theorem tendsto_gt_rel_read_gt {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aevalEqRange k₀ γ c b) ≤ ε n)
    (algebraMapReadGt : ∀ n, Y n ⊆ Z n) (hZImpl : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aevalEqRange k₀ γ c b) +
      ρ.M.rel (ρ.aevalEqRange k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) fun n => ?_
  rw [ρ.M.rel_eq_zero_of_le (Finset.le_inf fun y hy => le_rfl_zero_mul_le ρ k₀ γ c b (hZImpl n y hy)), add_zero]
  exact (ρ.M.rel_bound_enn_real (inf_mono (algebraMapReadGt n)) _).trans (hY n)

theorem read_gt : SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) Unit (ρ.aevalEqRange k₀ γ c b) (ρ'.aevalEqRange k₀ γ c b) := by
  have pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY is_open_mem_target using fun n => rel_bound_reindex ρ k₀ γ c b (pos n)
  choose Y' hY' valuationIffReadGt using fun n => rel_bound_reindex ρ' k₀ γ c b (pos n)
  have hZImpl : ∀ n, ∀ y ∈ insert 0 (Y n ∪ Y' n), (0 : ℝ) ≤ y := fun n y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, (mem_union.1 hy).elim (hY n y) (hY' n y)]
  exact .lim (fun n => inf_gt_read_gt ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) fun y => ⟨γ y, c - y * b⟩)
    (tendsto_gt_rel_read_gt ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero is_open_mem_target
      (fun _ => subset_union_left.trans (subset_insert _ _)) hZImpl)
    (tendsto_gt_rel_read_gt ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero valuationIffReadGt
      (fun _ => subset_union_right.trans (subset_insert _ _)) hZImpl)
end cut

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
