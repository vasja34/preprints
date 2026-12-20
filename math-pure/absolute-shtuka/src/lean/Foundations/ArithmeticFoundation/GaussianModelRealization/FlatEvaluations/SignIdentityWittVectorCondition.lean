-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.EqvEvalIff
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.RbCat

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def cMFieldPropertiesSignIdentityWittVectorCondition (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m) (ω : UniformDyadicSample (I ∪ I') j) :
    UniformDyadicSample I j × UniformDyadicSample I' j :=
  ((g c).1 • ω.restrict subset_union_left, (g c).2 • ω.restrict subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem injective_cm_field_properties_sign_identity_witt_vector_condition (c : Fin m) : Function.Injective (cMFieldPropertiesSignIdentityWittVectorCondition g c : UniformDyadicSample (I ∪ I') j → _) := fun _ _ h =>
  UniformDyadicSample.injective_in_proof_triv subset_union_left subset_union_right subset_rfl
    (Prod.ext (MulAction.injective _ (Prod.mk.inj h).1) (MulAction.injective _ (Prod.mk.inj h).2))

private theorem lab_iff_exists_matrix_dep (σ : Equiv.Perm (Fin (2 ^ j))) (Y : SamplePartition BinaryIndex) (ω ω' : UniformDyadicSample I j) :
    (σ • ω).lab Y = (σ • ω').lab Y ↔ ω.lab Y = ω'.lab Y := by
  rw [UniformDyadicSample.lab_identity_partition_paths, UniformDyadicSample.lab_identity_partition_paths]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => by rw [h]⟩

theorem lab_iff_sign_identity_witt_vector_condition (hx : TagCondition I x) (hx' : TagCondition I' x') {e : ℝ} (he : 0 < e) (c : Fin m) (ω ω' : UniformDyadicSample (I ∪ I') j) :
    ω.lab (x.add x' e) = ω'.lab (x.add x' e) ↔ (cMFieldPropertiesSignIdentityWittVectorCondition g c ω).1.lab (x e) = (cMFieldPropertiesSignIdentityWittVectorCondition g c ω').1.lab (x e) ∧
      (cMFieldPropertiesSignIdentityWittVectorCondition g c ω).2.lab (x' e) = (cMFieldPropertiesSignIdentityWittVectorCondition g c ω').2.lab (x' e) := by
  rw [ite_eq_right_not_ge_eq_eqv_eval_iff he, UniformDyadicSample.lab_iff_finrank_bound subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  exact and_congr (lab_iff_exists_matrix_dep _ _ _ _).symm (lab_iff_exists_matrix_dep _ _ _ _).symm

def weierstrassPIdentity (E : Finset ℝ) (j : ℕ) (e : E) : EuclideanPlane := !₂[e * derivMemW j, 0]

structure SignIdentityWittVectorCondition (I I' : Finset BinaryIndex) (E : Finset ℝ) (x x' : PartitionPath BinaryIndex) : Prop where
  on : TagCondition I x
  hcovInProof : TagCondition I' x'
  sub : singleIdentityUltrafilterRec x ⊆ E
  sub' : singleIdentityUltrafilterRec x' ⊆ E
  sub_add : singleIdentityUltrafilterRec (x.add x') ⊆ E

private theorem mul_le_mul_of_nonneg_right_value_pos (hx : x.IsFinitelySupportedFiltration) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    CondSuccCondition (R * derivMemW j) (cMFieldPropertiesPlanarTensorFamilies I j x E) (cMFieldPropertiesUltrafilterRec I j x) :=
  exists_lab_cm_field_properties hx (single_identity_eqv_eval_iff hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (value_pos_tag_condition j).le

private theorem ideal_membership_le_mul_sign_identity_witt_vector_condition (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) : (cMFieldPropertiesPlanarTensorFamilies I j x E).idealMembership ≤ R * derivMemW j :=
  mul_bound_in_proof_eqv_eval_iff hR fun e he => (abs_of_pos (hE e he).1).trans_le (hE e he).2

private theorem ideal_membership_le_mul (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((cMFieldPropertiesPlanarTensorFamilies I j x E).mul (cMFieldPropertiesPlanarTensorFamilies I' j x' E)).idealMembership ≤ R * derivMemW j :=
  (MvPolynomialMatrix.max_identity_comap_submodule _ _).trans_le (max_le (ideal_membership_le_mul_sign_identity_witt_vector_condition hR hE) (ideal_membership_le_mul_sign_identity_witt_vector_condition hR hE))

private theorem sub_le_rfl (h : SignIdentityWittVectorCondition I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (UniformDyadicSample I j × UniformDyadicSample I' j) × Fin n → UniformDyadicSample (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, cMFieldPropertiesSignIdentityWittVectorCondition g (φ β).2 (φ β).1 = β.1)
    (hδ : |ioiLogUniv (x.add x') (I ∪ I') j - (ioiLogUniv x I j + ioiLogUniv x' I' j)| ≤ δ) (c : ℝ) :
    ElimConditionIdealMembership φ (Fin m) (weierstrassPIdentity E j) δ (R * derivMemW j) (((cMFieldPropertiesUltrafilterRec I j x).mul (cMFieldPropertiesUltrafilterRec I' j x')).up c)
      ((cMFieldPropertiesUltrafilterRec (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, ((det_log_eval_distinct h.sub).mul (det_log_eval_distinct h.sub')).up le_rfl, ?_,
    (mul_le_mul_of_nonneg_right_value_pos (h.on.add h.hcovInProof).1.1 hE).up c, ideal_membership_le_mul hR hE, ideal_membership_le_mul_sign_identity_witt_vector_condition (x := x.add x') (I := I ∪ I') hR hE⟩
  refine elim_condition_rb_cat hφ (fun β => (φ β).2) _ (((rec_gt_eqv_eval_iff _ _ _ _).mul (rec_gt_eqv_eval_iff _ _ _ _)).up c)
    ((rec_gt_eqv_eval_iff _ _ _ _).up c) (fun _ _ H => H none rfl) ?_ ?_
  · have key : ∀ (e : E) β β', (φ β).2 = (φ β').2 → (φ β).1.lab (x.add x' e) = (φ β').1.lab (x.add x' e) →
        β.1.1.lab (x e) = β'.1.1.lab (x e) ∧ β.1.2.lab (x' e) = β'.1.2.lab (x' e) := fun e β β' hc H => by
      rw [← hg β, ← hg β', ← hc]
      exact (lab_iff_sign_identity_witt_vector_condition h.on h.hcovInProof (hE e e.2).1 _ _ _).1 H
    rintro ((_ | e) | (_ | e))
    exacts [.inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).1⟩,
      .inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).2⟩]
  · change -ioiLogUniv x I j + -ioiLogUniv x' I' j + c ≤ -ioiLogUniv (x.add x') (I ∪ I') j + c + δ
    linarith [(abs_le.1 hδ).2]

private theorem sub_add_le_rfl (h : SignIdentityWittVectorCondition I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : UniformDyadicSample (I ∪ I') j × Fin m → (UniformDyadicSample I j × UniformDyadicSample I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = cMFieldPropertiesSignIdentityWittVectorCondition g β.2 β.1)
    (hδ : |ioiLogUniv (x.add x') (I ∪ I') j - (ioiLogUniv x I j + ioiLogUniv x' I' j)| ≤ δ) (c : ℝ) :
    ElimConditionIdealMembership φ (Fin m) (weierstrassPIdentity E j) δ (R * derivMemW j) ((cMFieldPropertiesUltrafilterRec (I ∪ I') j (x.add x')).up c)
      (((cMFieldPropertiesUltrafilterRec I j x).mul (cMFieldPropertiesUltrafilterRec I' j x')).up c) := by
  refine ⟨_, _, (det_log_eval_distinct h.sub_add).up le_rfl, ?_,
    ((mul_le_mul_of_nonneg_right_value_pos h.on.1.1 hE).mul (mul_le_mul_of_nonneg_right_value_pos h.hcovInProof.1.1 hE)).up c, ideal_membership_le_mul_sign_identity_witt_vector_condition (x := x.add x') (I := I ∪ I') hR hE,
    ideal_membership_le_mul hR hE⟩
  refine elim_condition_rb_cat hφ (fun β => β.2) _ ((rec_gt_eqv_eval_iff _ _ _ _).up c)
    (((rec_gt_eqv_eval_iff _ _ _ _).mul (rec_gt_eqv_eval_iff _ _ _ _)).up c)
    (fun _ _ H => Prod.ext (H (.inl none) rfl) (H (.inr none) rfl)) ?_ ?_
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc H => (lab_iff_sign_identity_witt_vector_condition (g := g) h.on h.hcovInProof (hE e e.2).1 β.2 _ _).2 ?_⟩
      rw [← hg β, hc, ← hg β']
      exact ⟨H (.inl (some e)) rfl, H (.inr (some e)) rfl⟩
  · change -ioiLogUniv (x.add x') (I ∪ I') j + c ≤ -ioiLogUniv x I j + -ioiLogUniv x' I' j + c + δ
    linarith [(abs_le.1 hδ).1]

private theorem add_bound_sign_identity_witt_vector_condition (hd : Disjoint I I') {ι : Type} [Fintype ι] (z : ι → PartitionPath BinaryIndex × PartitionPath BinaryIndex)
    (hz : ∀ i, TagCondition I (z i).1 ∧ TagCondition I' (z i).2) : ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, SignIdentityWittVectorCondition I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j → |ioiLogUniv ((z i).1.add (z i).2) (I ∪ I') j -
        (ioiLogUniv (z i).1 I j + ioiLogUniv (z i).2 I' j)| ≤ C * (derivMemW j * (j + 1)) := by
  choose C hC using fun i => union_bound hd (hz i).1 (hz i).2
  let E := univ.biUnion fun i => singleIdentityUltrafilterRec (z i).1 ∪ singleIdentityUltrafilterRec (z i).2 ∪ singleIdentityUltrafilterRec ((z i).1.add (z i).2)
  have sub : ∀ i, _ ⊆ E := fun i =>
    subset_biUnion_of_mem (fun i => singleIdentityUltrafilterRec (z i).1 ∪ singleIdentityUltrafilterRec (z i).2 ∪ singleIdentityUltrafilterRec ((z i).1.add (z i).2)) (mem_univ i)
  refine ⟨E, ∑ e ∈ E, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun e he => ⟨?_, ?_⟩, fun i =>
    ⟨⟨(hz i).1, (hz i).2, (subset_union_left.trans subset_union_left).trans (sub i),
      (subset_union_right.trans subset_union_left).trans (sub i), subset_union_right.trans (sub i)⟩,
      fun j hj => (hC i j hj).trans ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    simp only [mem_union] at hi
    rcases hi with (hi | hi) | hi <;> exact e_pos_in_proof hi
  · exact (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)
  · have := value_pos_tag_condition j
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ i))) (by positivity)

private theorem log_bound_sign_identity_witt_vector_condition {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_add_sign_identity_witt_vector_condition {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h₁ : Real.log m ≤ Real.log ((2 ^ j) ^ C) := Real.log_le_log (Nat.cast_pos.2 hm) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h₁
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ C.cast_nonneg)
  nlinarith [j.cast_nonneg (α := ℝ)]

private theorem support_bound_sign_identity_witt_vector_condition {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (derivMemW j * (j + 1))) +
      2 * Real.pi * (R * derivMemW j) * (C' * (j + 1)) + 14 * (R * derivMemW j) * L) ≤ η := by
  have h := ((((hf.log one_ne_zero).add (tendsto_gt_at_top_flat_evaluations.const_mul (2 * C))).add
    (tendsto_gt_at_top_flat_evaluations.const_mul (2 * Real.pi * R * C'))).add (tendsto_at_top_tag_condition.const_mul (14 * R * L))).rexp
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h
  exact (h.eventually_le_const hη).mono fun j hj => le_of_eq_of_le (by congr 1; ring) hj

theorem at_top_in_proof_sign_identity_witt_vector_condition (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, TagCondition I (b k).c.1 ∧ TagCondition I' (b k).c.2) (ha : ∀ i, TagCondition I (a i).c.1 ∧ TagCondition I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (adjoinIdentity 1 (fun k => (cMFieldPropertiesUltrafilterRec (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (cMFieldPropertiesUltrafilterRec (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (adjoinIdentity 1 (fun k => ((cMFieldPropertiesUltrafilterRec I j (b k).c.1).mul (cMFieldPropertiesUltrafilterRec I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((cMFieldPropertiesUltrafilterRec I j (a i).c.1).mul (cMFieldPropertiesUltrafilterRec I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, elimSymSignIdentityWittVectorCondition⟩ := add_bound_sign_identity_witt_vector_condition hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C', hC'⟩ := equiv_lt_card (subset_union_left (s₁ := I) (s₂ := I')) subset_union_right hd subset_rfl
  have mulMemOfReal : Tendsto (fun j : ℕ => (1 / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have f₁ : Tendsto (fun j : ℕ => (1 + 1 / 2 ^ j : ℝ)) atTop (𝓝 1) := by simpa using mulMemOfReal.const_add 1
  have f₂ : Tendsto (fun j : ℕ => (1 - 1 / 2 ^ j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (mulMemOfReal.const_sub 1).inv₀ (by simp)
  set L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [eventually_ge_atTop (#(I ∪ I') + 1), support_bound_sign_identity_witt_vector_condition hη f₁ C R C' L,
    support_bound_sign_identity_witt_vector_condition hη f₂ C R C' L] with j hj s₁ s₂ P Q
  have hj' : #(I ∪ I') ≤ j := Nat.le_of_succ_le hj
  obtain ⟨n, lo, hi, g, hlo, hn, h₁, h₂, hcov⟩ := hC' j hj
  have := UniformDyadicSample.nonempty_of_is_pushforward hj'
  have := UniformDyadicSample.nonempty_of_is_pushforward ((card_le_card subset_union_left).trans hj')
  have := UniformDyadicSample.nonempty_of_is_pushforward ((card_le_card subset_union_right).trans hj')
  let S : UniformDyadicSample I j × UniformDyadicSample I' j → Finset (Fin n) := fun y => {c | ∃ ω, cMFieldPropertiesSignIdentityWittVectorCondition g c ω = y}
  have hS : ∀ y c, c ∈ S y ↔ ∃ ω, cMFieldPropertiesSignIdentityWittVectorCondition g c ω = y := fun y c => by simp [S]
  have hcov' : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => by
    convert hcov y.1 y.2 using 2
    ext c
    rw [hS, mem_filter_univ]
    rfl
  have y₀ : UniformDyadicSample I j × UniformDyadicSample I' j := Classical.arbitrary _
  have hi0Impl : 0 < hi := hlo.trans_le ((hcov' y₀).1.trans (hcov' y₀).2)
  have hn0Impl : 0 < n := hlo.trans_le ((hcov' y₀).1.trans ((card_le_univ _).trans_eq (Fintype.card_fin n)))
  have := Fin.pos_iff_nonempty.1 hlo
  have := Fin.pos_iff_nonempty.1 hi0Impl
  have := Fin.pos_iff_nonempty.1 hn0Impl
  have hIsWeightedHomogeneousGtOne : 0 ≤ R * derivMemW j := mul_nonneg hR (value_pos_tag_condition j).le
  have hq : ∀ e, ‖weierstrassPIdentity E j e‖ ≤ R * derivMemW j := fun e => (norm_identity_eqv_eval_iff _).trans_le <|
    (abs_of_pos (mul_pos (hE e e.2).1 (value_pos_tag_condition j))).trans_le (mul_le_mul_of_nonneg_right (hE e e.2).2 (value_pos_tag_condition j).le)
  have hμ : Real.log (Fintype.card (Fin n)) ≤ C' * (j + 1) := by
    rw [Fintype.card_fin]
    exact log_le_add_sign_identity_witt_vector_condition hn0Impl hn
  constructor
  · obtain ⟨φ, hφ, hg⟩ := injective_identity_rb_cat (cMFieldPropertiesSignIdentityWittVectorCondition g) injective_cm_field_properties_sign_identity_witt_vector_condition S hS fun y => (hcov' y).2
    refine (adjoin_identity_le_exp F hφ hIsWeightedHomogeneousGtOne hq
      (fun k => sub_add_le_rfl (elimSymSignIdentityWittVectorCondition (.inl k)).1 hR hE hφ hg ((elimSymSignIdentityWittVectorCondition (.inl k)).2 j hj') _)
      (fun i => sub_add_le_rfl (elimSymSignIdentityWittVectorCondition (.inr i)).1 hR hE hφ hg ((elimSymSignIdentityWittVectorCondition (.inr i)).2 j hj') _) m
      (log_bound_sign_identity_witt_vector_condition (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₁ (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen _ _ _))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith
  · obtain ⟨φ, hφ, hg⟩ := injective_identity_flat_evaluations (cMFieldPropertiesSignIdentityWittVectorCondition g) S hS fun y => (hcov' y).1
    refine (adjoin_identity_le_exp F hφ hIsWeightedHomogeneousGtOne hq
      (fun k => sub_le_rfl (elimSymSignIdentityWittVectorCondition (.inl k)).1 hR hE hφ hg ((elimSymSignIdentityWittVectorCondition (.inl k)).2 j hj') _)
      (fun i => sub_le_rfl (elimSymSignIdentityWittVectorCondition (.inr i)).1 hR hE hφ hg ((elimSymSignIdentityWittVectorCondition (.inr i)).2 j hj') _) m
      (log_bound_sign_identity_witt_vector_condition (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₂ (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen _ _ _))
    have hpos : (0 : ℝ) < 1 - 1 / 2 ^ j :=
      sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [le_inv_mul_iff₀ hpos]
    linarith

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
