-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.IdealMemAdjoin
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.SignIdentityWittVectorCondition

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I I' J : Finset BinaryIndex} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (j : ℕ) : ℝ :=
  (adjoinIdentity 1 (fun k => (cMFieldPropertiesUltrafilterRec I j (b k).c).up (-(b k).h)) (fun i => (cMFieldPropertiesUltrafilterRec I j (a i).c).up (a i).h) m).ex F 1

theorem elim_distinct_le_at_top : (elimDistinct : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem tag_eq {A B : Type} (e : MvPolynomialMatrix A) (f : MvPolynomialMatrix B) (c : ℝ) : (e.mul f).up c = (e.up c).mul f := by
  simp only [MvPolynomialMatrix.mul, MvPolynomialMatrix.up]
  congr 1
  ring

private theorem u_le_v_tag_kronecker_map {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 (1 * v)) :=
    (tendsto_id.mul_const v).mono_left nhdsWithin_le_nhds
  rw [one_mul] at this
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

private theorem tendsto_gt_aeval_iff (I' : Finset BinaryIndex) {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) elimDistinct (𝓝 v)) :
    Tendsto (fun j => (adjoinIdentity 1 (fun k : κ × Unit => ((cMFieldPropertiesUltrafilterRec I j (b k.1).c).mul (cMFieldPropertiesUltrafilterRec I' j .zero)).up (-(b k.1).h))
      (fun i : ι × Unit => ((cMFieldPropertiesUltrafilterRec I j (a i.1).c).mul (cMFieldPropertiesUltrafilterRec I' j .zero)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) elimDistinct (𝓝 v) := by
  let R : ℕ → ℝ := fun j => ∑ k, (cMFieldPropertiesUltrafilterRec I j (b k).c).idealMembership + ∑ i, (cMFieldPropertiesUltrafilterRec I j (a i).c).idealMembership
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun k _ => tendsto_gt_at_top_eqv_eval_iff I (b k).c).add
      (tendsto_finsetSum univ fun i _ => tendsto_gt_at_top_eqv_eval_iff I (a i).c)
  have hupImpl := h.mul ((((hR.mono_left elim_distinct_le_at_top).const_mul 7).mul_const
    (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one v] at hupImpl
  have key : ∀ᶠ j in (elimDistinct : Filter ℕ), max #I #I' ≤ j := (eventually_ge_atTop _).filter_mono elim_distinct_le_at_top
  have both : ∀ᶠ j in (elimDistinct : Filter ℕ), _ := key.mono fun j hj => by
    have := UniformDyadicSample.nonempty_of_is_pushforward (max_le_iff.1 hj).1
    have := UniformDyadicSample.nonempty_of_is_pushforward (max_le_iff.1 hj).2
    have hb : 0 ≤ ∑ k, (cMFieldPropertiesUltrafilterRec I j (b k).c).idealMembership := sum_nonneg fun _ _ => MvPolynomialMatrix.value_nonneg_planar_tensor_families _
    have ha : 0 ≤ ∑ i, (cMFieldPropertiesUltrafilterRec I j (a i).c).idealMembership := sum_nonneg fun _ _ => MvPolynomialMatrix.value_nonneg_planar_tensor_families _
    have hp : (MvPolynomialMatrix.sub_polynomial_matrix_congruence (UniformDyadicSample I' j)).idealMembership ≤ R j := (ideal_membership_eq_zero _).trans_le (add_nonneg hb ha)
    have H := adjoin_identity_matrix F (s := 1) (R := R j) one_pos (fun k => (cMFieldPropertiesUltrafilterRec I j (b k).c).up (-(b k).h))
      (fun i => (cMFieldPropertiesUltrafilterRec I j (a i).c).up (a i).h) m (fun _ : Unit => MvPolynomialMatrix.sub_polynomial_matrix_congruence (UniformDyadicSample I' j))
      (fun _ : Unit => MvPolynomialMatrix.sub_polynomial_matrix_congruence _) 1 (add_nonneg hb ha)
      (fun k => (single_le_sum (f := fun k => (cMFieldPropertiesUltrafilterRec I j (b k).c).idealMembership) (fun _ _ => MvPolynomialMatrix.value_nonneg_planar_tensor_families _)
        (mem_univ k)).trans (le_add_of_nonneg_right ha))
      (fun i => (single_le_sum (f := fun i => (cMFieldPropertiesUltrafilterRec I j (a i).c).idealMembership) (fun _ _ => MvPolynomialMatrix.value_nonneg_planar_tensor_families _)
        (mem_univ i)).trans (le_add_of_nonneg_left hb)) (fun _ => hp) fun _ => hp
    simp only [adjoin_identity_identity, one_identity_comap_submodule F zero_le_one, mul_one] at H
    exact H
  simp only [tag_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hupImpl (both.mono fun j hj => hj.1.trans ?_)
    (both.mono fun j hj => le_trans ?_ (hj.2.trans_eq (by simp only [val, Fintype.card_prod])))
  · exact KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_comap_submodule (fun _ => (MvPolynomialMatrix.ZXCondition.refl_impl _).mul aeval_iff_eqv_eval_iff.2)
      (fun _ => (MvPolynomialMatrix.ZXCondition.refl_impl _).mul aeval_iff_eqv_eval_iff.2) _) one_pos
  · exact KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_comap_submodule (fun _ => (MvPolynomialMatrix.ZXCondition.refl_impl _).mul aeval_iff_eqv_eval_iff.1)
      (fun _ => (MvPolynomialMatrix.ZXCondition.refl_impl _).mul aeval_iff_eqv_eval_iff.1) _) one_pos

private theorem v_identity_tag_kronecker_map (hd : Disjoint I I') {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, TagCondition I (b k).c) (ha : ∀ i, TagCondition I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) elimDistinct (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) elimDistinct (𝓝 v')) : v' = v := by
  have hQ := tendsto_gt_aeval_iff I' h
  have cover := fun η (hη : 1 < η) => (at_top_in_proof_sign_identity_witt_vector_condition F hd (fun k : κ × Unit => ⟨((b k.1).c, .zero), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .zero), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
    (fun k => ⟨hb k.1, aeval_iff_value_nonneg I'⟩) (fun i => ⟨ha i.1, aeval_iff_value_nonneg I'⟩) hη).filter_mono elim_distinct_le_at_top
  simp only [(aeval_iff_eq_x _).1] at cover
  exact le_antisymm
    (u_le_v_tag_kronecker_map fun η hη => le_of_tendsto_of_tendsto h' (hQ.const_mul η) ((cover η hη).mono fun _ H => H.1))
    (u_le_v_tag_kronecker_map fun η hη => le_of_tendsto_of_tendsto hQ (h'.const_mul η) ((cover η hη).mono fun _ H => H.2))


open Classical in
def aevalIffTagKroneckerMap (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : PartitionPath BinaryIndex := if TagCondition I x then x else .zero

theorem aeval_iff_tag_kronecker_map (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : TagCondition I (aevalIffTagKroneckerMap I x) := by
  unfold aevalIffTagKroneckerMap
  split_ifs with h
  exacts [h, aeval_iff_value_nonneg I]

theorem aeval_iff_eq_x_tag_kronecker_map {x : PartitionPath BinaryIndex} (h : TagCondition I x) : aevalIffTagKroneckerMap I x = x := by classical exact ite_eq_left h

structure FlatLimTagData (F : Flat) (I : Finset BinaryIndex) (r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ), Tendsto (val F I (Tag.map (aevalIffTagKroneckerMap I) ∘ b) (Tag.map (aevalIffTagKroneckerMap I) ∘ a) m) elimDistinct (𝓝 (r.N b a m))

theorem exists_elim_distinct_filter_tag_kronecker_map (F : Flat) (I : Finset BinaryIndex) : ∃ r, FlatLimTagData F I r ∧ r.LocSubmoduleConditionScalarSubmoduleMaps := by
  have hs : TendstoIdealMembershipCondition (elimDistinct : Filter ℕ) fun c j => cMFieldPropertiesUltrafilterRec I j (aevalIffTagKroneckerMap I c) := fun c =>
    (tendsto_gt_at_top_eqv_eval_iff I _).mono_left elim_distinct_le_at_top
  obtain ⟨r, hr, hr'⟩ := exists_data_at_to_nn_real F elimDistinct one_pos _ _ hs hs fun c k =>
    (at_top_le_b F (aeval_iff_tag_kronecker_map I c) (aeval_iff_tag_kronecker_map I k) one_pos).imp fun _ h => h.filter_mono elim_distinct_le_at_top
  refine ⟨r, ⟨fun b a m => ?_⟩, hr'⟩
  have := hr b a m
  simp only [one_mul] at this
  exact this

omit [Fintype ι] in
private theorem tag_eq_a {a : ι → Tag (PartitionPath BinaryIndex)} (ha : ∀ i, TagCondition I (a i).c) : Tag.map (aevalIffTagKroneckerMap I) ∘ a = a :=
  funext fun i => Tag.ext (aeval_iff_eq_x_tag_kronecker_map (ha i)) rfl

theorem FlatLimTagData.tendsto_gt_at_top_tag_kronecker_map {r} (h : FlatLimTagData F I r) {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    (hb : ∀ k, TagCondition I (b k).c) (ha : ∀ i, TagCondition I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) elimDistinct (𝓝 (r.N b a m)) := by
  have := h.lim b a m
  rwa [tag_eq_a hb, tag_eq_a ha] at this

theorem FlatLimTagData.tendsto_elim_distinct {r} (h : FlatLimTagData F J r) (hJImpl : I ⊆ J) {b : κ → Tag (PartitionPath BinaryIndex)}
    {a : ι → Tag (PartitionPath BinaryIndex)} (hb : ∀ k, TagCondition I (b k).c) (ha : ∀ i, TagCondition I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) elimDistinct (𝓝 (r.N b a m)) := by
  obtain ⟨r', hr', -⟩ := exists_elim_distinct_filter_tag_kronecker_map F I
  obtain ⟨I', hd, rfl⟩ : ∃ I', Disjoint I I' ∧ I ∪ I' = J := ⟨J \ I, disjoint_sdiff, union_sdiff_of_subset hJImpl⟩
  have hm : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext k i
    simp
  have H := h.tendsto_gt_at_top_tag_kronecker_map (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => (hb k.1).mono hJImpl) (fun i => (ha i.1).mono hJImpl) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
  have H' : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)) = r.N b a m :=
    hm ▸ r.reindex_impl b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← H', v_identity_tag_kronecker_map hd hb ha (hr'.tendsto_gt_at_top_tag_kronecker_map hb ha m) H]
  exact hr'.tendsto_gt_at_top_tag_kronecker_map hb ha m

private theorem aeval_iff_identity_tag_kronecker_map (x : PartitionPath BinaryIndex) : ∃ I x', TagCondition I x' ∧ ∀ J, I ⊆ J → aevalIffTagKroneckerMap J x = x' := by
  by_cases h : ∃ I, TagCondition I x
  · obtain ⟨I, h⟩ := h
    exact ⟨I, x, h, fun J hJImpl => aeval_iff_eq_x_tag_kronecker_map (h.mono hJImpl)⟩
  · classical
    exact ⟨∅, .zero, aeval_iff_value_nonneg _, fun J _ => ite_eq_right fun H => h ⟨J, H⟩⟩

private theorem at_top_eq_v {r : Finset BinaryIndex → CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : ∀ J, FlatLimTagData F J (r J))
    (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ) :
    ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose submoduleHb submoduleValid hb hb' using fun k => aeval_iff_identity_tag_kronecker_map (b k).c
  choose Ia xa ha ha' using fun i => aeval_iff_identity_tag_kronecker_map (a i).c
  let I := univ.biUnion submoduleHb ∪ univ.biUnion Ia
  have constantCoeffEqAdd : ∀ k, submoduleHb k ⊆ I := fun k => (subset_biUnion_of_mem submoduleHb (mem_univ k)).trans subset_union_left
  have mulBoundInProof : ∀ i, Ia i ⊆ I := fun i => (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (PartitionPath BinaryIndex) := fun k => ⟨submoduleValid k, (b k).h⟩
  let a' : ι → Tag (PartitionPath BinaryIndex) := fun i => ⟨xa i, (a i).h⟩
  have pb : ∀ k, TagCondition I (b' k).c := fun k => (hb k).mono (constantCoeffEqAdd k)
  have pa : ∀ i, TagCondition I (a' i).c := fun i => (ha i).mono (mulBoundInProof i)
  refine ⟨(r I).N b' a' m, (eventually_ge_atTop I).mono fun J hJImpl => NNReal.coe_injective ?_⟩
  have evalIdentity : Tag.map (aevalIffTagKroneckerMap J) ∘ b = b' := funext fun k => Tag.ext (hb' k J ((constantCoeffEqAdd k).trans hJImpl)) rfl
  have singleIdentity : Tag.map (aevalIffTagKroneckerMap J) ∘ a = a' := funext fun i => Tag.ext (ha' i J ((mulBoundInProof i).trans hJImpl)) rfl
  have h₁ := (h J).lim b a m
  rw [evalIdentity, singleIdentity] at h₁
  exact (tendsto_nhds_unique h₁ ((h J).tendsto_gt_at_top_tag_kronecker_map (fun k => (pb k).mono hJImpl) (fun i => (pa i).mono hJImpl) m)).trans
    (tendsto_nhds_unique ((h J).tendsto_elim_distinct hJImpl pb pa m) ((h I).tendsto_gt_at_top_tag_kronecker_map pb pa m))

theorem exists_ultrafilter_of_le (F : Flat) : ∃ r, TagMatrixConditionUltrafilterRec F r ∧ r.LocSubmoduleConditionScalarSubmoduleMaps := by
  choose r hr hs using exists_elim_distinct_filter_tag_kronecker_map F
  have h𝒰 := Ultrafilter.of_le (atTop : Filter (Finset BinaryIndex))
  obtain ⟨r', hr'⟩ := PreorderMatrixColTagData.exists_tendsto_filter (Ultrafilter.of atTop) r fun b a => by
    obtain ⟨v, hvImpl⟩ := at_top_eq_v hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (hvImpl.filter_mono h𝒰).mono fun J hJImpl => (congrArg NNReal.toReal hJImpl).le⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
      (m : Matrix κ ι ℚ), ∀ᶠ J in atTop, r'.N b a m = (r J).N b a m := fun b a m => by
    obtain ⟨v, hvImpl⟩ := at_top_eq_v hr b a m
    rw [tendsto_nhds_unique (hr' b a m) (tendsto_const_nhds.congr' ((hvImpl.filter_mono h𝒰).mono fun _ h => h.symm))]
    exact hvImpl.mono fun _ h => h.symm
  refine ⟨r', fun I ι κ _ _ b a m hb ha => ?_, fun b a m c => ?_, fun b a m c => ?_⟩
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (eventually_ge_atTop I)).exists
    exact h₁ ▸ (hr J).tendsto_elim_distinct h₂ hb ha m
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key b (Tag.up c ∘ a) m)).exists
    rw [h₁, h₂, (hs J).col]
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key (Tag.up c ∘ b) a m)).exists
    rw [h₁, h₂, (hs J).row]

theorem tag_transpose_tag_kronecker_map {F F' : Flat} (hm : ExpMulCondition F F') {r} (h : TagMatrixConditionUltrafilterRec F r) : TagMatrixConditionUltrafilterRec F' r.matrixGeneralLinearGroup := by
  intro I ι κ _ _ b a m hb ha
  rw [PreorderMatrixColTagData.tag_identity]
  refine (h I (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [transpose_identity hm]
  simp only [Function.comp, Tag.existsCharZeroIsAlgClosed, neg_neg]
  exact le_antisymm
    (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_comap_submodule (fun _ => eqv_in_proof_eqv_eval_iff.2.up le_rfl) (fun _ => eqv_in_proof_eqv_eval_iff.2.up le_rfl) _) one_pos)
    (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_comap_submodule (fun _ => eqv_in_proof_eqv_eval_iff.1.up le_rfl) (fun _ => eqv_in_proof_eqv_eval_iff.1.up le_rfl) _) one_pos)

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
