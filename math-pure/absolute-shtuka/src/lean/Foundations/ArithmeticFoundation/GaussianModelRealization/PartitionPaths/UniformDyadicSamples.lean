-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ElimInr
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.UniformMordellCountSharpEqRoot
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.DetLogIff
import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.IntegrableOnEqSucc

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

abbrev MatrixAckData (I : Finset BinaryIndex) : Type := (n : I) → Fin (CoordinateAlphabet.size (n : BinaryIndex))

def UniformDyadicSample (I : Finset BinaryIndex) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → MatrixAckData I // ∀ a, #{i | ω i = a} * Fintype.card (MatrixAckData I) = 2 ^ j}

instance (I : Finset BinaryIndex) (j : ℕ) : Fintype (UniformDyadicSample I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset BinaryIndex) (j : ℕ) : DecidableEq (UniformDyadicSample I j) := inferInstanceAs (DecidableEq {_ω // _})

abbrev OnePointZModCondition (I : Finset BinaryIndex) (j : ℕ) : Type := Fin (2 ^ j) → Finset (MatrixAckData I)

variable {I J : Finset BinaryIndex} {j : ℕ}

open Classical in
def idealInclusion (Y : SamplePartition BinaryIndex) (a : MatrixAckData I) : Finset (MatrixAckData I) := univ.filter fun b => Y (extendByZero I a) (extendByZero I b)

def UniformDyadicSample.lab (Y : SamplePartition BinaryIndex) (ω : UniformDyadicSample I j) : OnePointZModCondition I j := fun i => idealInclusion Y (ω.1 i)

def logUnivUniformDyadicSamples (Y : SamplePartition BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  Real.log #(univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j))

def submoduleRatFunc (I : Finset BinaryIndex) (j : ℕ) : ℝ := Real.log (Fintype.card (UniformDyadicSample I j))

def derivMemW (j : ℕ) : ℝ := √(2 / 2 ^ j)

def ioiLogUniv (x : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : ℝ := derivMemW j / 2 * ∫ t in Set.Ioi (0 : ℝ), logUnivUniformDyadicSamples (x t) I j

def RenamingConditionUniformDyadicSamples (x : PartitionPath BinaryIndex) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem UniformDyadicSample.card_eq_pow (g : Equiv.Perm (Fin (2 ^ j))) (ω : UniformDyadicSample I j) (a : MatrixAckData I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (MatrixAckData I) = 2 ^ j := EqOfMulEqMulRightCardSubtypeTheory.AbelianVarietyMatrixPointsIntCast.put_gt ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (UniformDyadicSample I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.card_eq_pow g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem UniformDyadicSample.c_m_field_properties_eq (g : Equiv.Perm (Fin (2 ^ j))) (ω : UniformDyadicSample I j) (i) : (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem UniformDyadicSample.lab_identity_partition_paths (Y : SamplePartition BinaryIndex) (g : Equiv.Perm (Fin (2 ^ j))) (ω : UniformDyadicSample I j) :
    (g • ω).lab Y = fun i => ω.lab Y (g⁻¹ i) := rfl

theorem UniformDyadicSample.resultant_membership (h : I ⊆ J) (ω : UniformDyadicSample J j) (a : MatrixAckData I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (MatrixAckData I) = 2 ^ j :=
  EqOfMulEqMulRightCardSubtypeTheory.AbelianVarietyMatrixPointsIntCast.map ω.2 (EqOfMulEqMulRightCardSubtypeTheory.card_in_proof_put_card_equiv h fun n : BinaryIndex => Fin (CoordinateAlphabet.size n)) a

def UniformDyadicSample.restrict (h : I ⊆ J) (ω : UniformDyadicSample J j) : UniformDyadicSample I j := ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.resultant_membership h⟩

private theorem card_identity_uniform_dyadic_samples : Fintype.card (MatrixAckData I) = 2 ^ #I := by
  rw [Fintype.card_pi, ← Fintype.card_coe, ← card_univ, ← prod_const]
  exact prod_congr rfl fun _ _ => Fintype.card_fin 2

private theorem card_identity_partition_paths (h : #I ≤ j) : Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (MatrixAckData I) := by
  rw [Fintype.card_fin, card_identity_uniform_dyadic_samples, ← pow_add, Nat.sub_add_cancel h]

private theorem dite_eq_left_eq_uniform_dyadic_samples (a : MatrixAckData I) (n : I) : extendByZero I a n = a n := dite_eq_left n.2

private theorem injective_size_carrier : Function.Injective (extendByZero I : MatrixAckData I → SampleSpace BinaryIndex) := fun a b e =>
  funext fun n => by rw [← dite_eq_left_eq_uniform_dyadic_samples a, e, dite_eq_left_eq_uniform_dyadic_samples]

private theorem ideal_inclusion_iff_low {Y : SamplePartition BinaryIndex} {a b : MatrixAckData I} : idealInclusion Y a = idealInclusion Y b ↔ Y (extendByZero I a) (extendByZero I b) := by
  simp only [idealInclusion, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (h b).2 (Y.refl _), fun h c => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

private theorem UniformDyadicSample.lab_iff {Y : SamplePartition BinaryIndex} {ω ω' : UniformDyadicSample I j} :
    ω.lab Y = ω'.lab Y ↔ ∀ i, Y (extendByZero I (ω.1 i)) (extendByZero I (ω'.1 i)) := by
  simp only [funext_iff, UniformDyadicSample.lab, ideal_inclusion_iff_low]

theorem UniformDyadicSample.nonempty_of_is_pushforward (h : #I ≤ j) : Nonempty (UniformDyadicSample I j) := by
  obtain ⟨ω, hω⟩ := EqOfMulEqMulRightCardSubtypeTheory.exists_card (card_identity_partition_paths h)
  exact ⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (UniformDyadicSample I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := EqOfMulEqMulRightCardSubtypeTheory.AbelianVarietyMatrixPointsIntCast.at_top_identity_put_card_equiv ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem exists_elim_inr_matrix {x : PartitionPath BinaryIndex} (hx : x.IsFinitelySupportedFiltration) : ∃ E, RenamingConditionUniformDyadicSamples x E := by
  obtain ⟨I, hx⟩ := hx
  let b (Y : SamplePartition BinaryIndex) : ℝ := sSup {u | x u = Y}
  refine ⟨(hx.finite.toFinset.image b).filter (0 < ·), fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  by_contra hNeInProof
  obtain ⟨ε, hε, hleft⟩ := hx.left t
  have hubImpl : t - ε ∈ upperBounds {u | x u = x s} := fun u hu => le_of_not_gt fun hlt => hNeInProof <| by
    rcases le_total u t with hut | hut
    · exact hu.symm.trans (hleft u ⟨hlt, hut⟩)
    · exact le_antisymm (hx.mono hst) ((hx.mono hut).trans_eq hu)
  have h₁ : s ≤ b (x s) := le_csSup ⟨_, hubImpl⟩ rfl
  have h₂ : b (x s) ≤ t - ε := csSup_le ⟨s, rfl⟩ hubImpl
  rcases hE (b (x s)) (mem_filter.2 ⟨mem_image_of_mem _ (by simp), hs.trans_le h₁⟩) with h | h <;> linarith

theorem RenamingConditionUniformDyadicSamples.mono {x : PartitionPath BinaryIndex} {E E' : Finset ℝ} (h : RenamingConditionUniformDyadicSamples x E) (hE : E ⊆ E') (h' : ∀ e ∈ E', 0 < e) :
    RenamingConditionUniformDyadicSamples x E' :=
  ⟨h', fun s t hs hst he => h.2 s t hs hst fun e hx => he e (hE hx)⟩

theorem UniformDyadicSample.injective_cm_field_properties : Function.Injective (UniformDyadicSample.lab ⊥ : UniformDyadicSample I j → OnePointZModCondition I j) :=
  fun _ _ e => Subtype.ext (funext fun i => injective_size_carrier (UniformDyadicSample.lab_iff.1 e i))

theorem UniformDyadicSample.lab_identity_uniform_dyadic_samples {Y Y' : SamplePartition BinaryIndex} (h : Y ≤ Y') {ω ω' : UniformDyadicSample I j} (e : ω.lab Y = ω'.lab Y) :
    ω.lab Y' = ω'.lab Y' :=
  UniformDyadicSample.lab_iff.2 fun i => h (UniformDyadicSample.lab_iff.1 e i)

theorem UniformDyadicSample.lab_iff_finrank_bound_uniform_dyadic_samples (h : I ⊆ J) {Y : SamplePartition BinaryIndex} (hY : Y.IsSupportedOn I) (ω ω' : UniformDyadicSample J j) :
    ω.lab Y = ω'.lab Y ↔ (ω.restrict h).lab Y = (ω'.restrict h).lab Y := by
  have hres (η : UniformDyadicSample J j) (i) : Y (extendByZero J (η.1 i)) (extendByZero I ((η.restrict h).1 i)) :=
    hY (ElimCondition.valuation_bound_iff.2 fun n hn => (dite_eq_left_eq_uniform_dyadic_samples _ ⟨n, h hn⟩).trans (dite_eq_left_eq_uniform_dyadic_samples ((η.restrict h).1 i) ⟨n, hn⟩).symm)
  simp only [UniformDyadicSample.lab_iff]
  exact forall_congr' fun i => ⟨fun e => Y.trans (Y.symm (hres ω i)) (Y.trans e (hres ω' i)),
    fun e => Y.trans (hres ω i) (Y.trans e (Y.symm (hres ω' i)))⟩

theorem log_univ_eq_zero : logUnivUniformDyadicSamples ⊤ I j = 0 := by
  have h : #(univ.image (UniformDyadicSample.lab ⊤ : UniformDyadicSample I j → OnePointZModCondition I j)) ≤ 1 := by
    simp only [card_le_one, mem_image]
    rintro _ ⟨ω, -, rfl⟩ _ ⟨ω', -, rfl⟩
    exact UniformDyadicSample.lab_iff.2 fun _ => trivial
  rw [logUnivUniformDyadicSamples]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]

theorem elim_inr_bound (I : Finset BinaryIndex) : ∃ C : ℝ, ∀ (Y : SamplePartition BinaryIndex) (j : ℕ), #I ≤ j →
    |logUnivUniformDyadicSamples Y I j - 2 ^ j * partitionEntropy I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (MatrixAckData I), fun Y j hj => ?_⟩
  have h := EqOfMulEqMulRightCardSubtypeTheory.log_card_uniform_mordell_count_sharp_eq_root (by positivity) (card_identity_partition_paths hj) (idealInclusion Y : MatrixAckData I → Finset (MatrixAckData I))
  have hlab : (EqOfMulEqMulRightCardSubtypeTheory.uniformMordellCountSharpEqRoot (Fin (2 ^ j)) (MatrixAckData I) (2 ^ j)).image (idealInclusion Y ∘ ·) =
      univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j) := by
    ext z
    simp only [mem_image, EqOfMulEqMulRightCardSubtypeTheory.iff_stirling, mem_univ, true_and]
    exact ⟨fun ⟨ω, hω, e⟩ => ⟨⟨ω, hω⟩, e⟩, fun ⟨ω, e⟩ => ⟨ω.1, ω.2, e⟩⟩
  have hAevalIdentityUniformDyadicSamples (a : MatrixAckData I) : ({b | idealInclusion Y b = idealInclusion Y a} : Finset (MatrixAckData I)) = idealInclusion Y a := by
    ext b
    rw [mem_filter_univ, eq_comm, ideal_inclusion_iff_low]
    simp only [idealInclusion, mem_filter, mem_univ, true_and]
  have differentiableOnEqExp : Real.log (2 ^ (j - #I) : ℕ) ≤ j := by
    rw [Nat.cast_pow, Real.log_pow]
    have h₂ : Real.log (2 : ℕ) ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by norm_num)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans (Nat.cast_le.2 (Nat.sub_le _ _))
  rw [Fintype.card_fin, hlab] at h
  simp only [hAevalIdentityUniformDyadicSamples, Nat.cast_pow (α := ℝ) 2 j, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem succ_identity {x : PartitionPath BinaryIndex} (hx : x.IsFinitelySupportedFiltration) {n : ℕ} (e : Fin (n + 1) → ℝ) (he : StrictMono e) (h0 : e 0 = 0)
    (hE : RenamingConditionUniformDyadicSamples x (univ.image fun α : Fin n => e α.succ)) (I : Finset BinaryIndex) (j : ℕ) :
    ioiLogUniv x I j = derivMemW j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * logUnivUniformDyadicSamples (x (e α.succ)) I j := by
  obtain ⟨I', hx⟩ := hx
  have hpos (α) : 0 ≤ e α := h0 ▸ he.monotone (Fin.zero_le α)
  have hstepImpl (α : Fin n) (t) (ht : t ∈ Set.Ioc (e α.castSucc) (e α.succ)) : x t = x (e α.succ) := by
    refine hE.2 _ _ ((hpos _).trans_lt ht.1) ht.2 fun _ hβ => ?_
    obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
    rcases lt_or_ge β α with h | h
    · exact .inl ((he.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt ht.1)
    · exact .inr (he.monotone (Fin.succ_le_succ_iff.2 h))
  have htop (t) (ht : e (Fin.last n) < t) : x t = ⊤ := by
    obtain ⟨u, hu⟩ := hx.high
    rcases le_total u t with h | h
    · exact top_le_iff.1 (hu.ge.trans (hx.mono h))
    · refine (hE.2 _ _ ((hpos _).trans_lt ht) h fun _ hβ => ?_).trans hu
      obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
      exact .inl ((he.monotone (Fin.le_last _)).trans_lt ht)
  rw [ioiLogUniv, ← h0, (EqOfMulEqMulRightCardSubtypeTheory.integrable_on_eq_succ e he.monotone (fun α => logUnivUniformDyadicSamples (x (e α.succ)) I j)
    (fun α t ht => by rw [hstepImpl α t ht]) fun t ht => by rw [htop t ht, log_univ_eq_zero]).2]

theorem derivation_identity (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → SamplePartition BinaryIndex) (hY : Monotone Y) (h0 : Y 0 ≤ coordinatePartition I)
    (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : UniformDyadicSample I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = logUnivUniformDyadicSamples (Y i.castSucc) I j - logUnivUniformDyadicSamples (Y i.succ) I j) ∧
      ∀ m ω ω', ω.lab (Y m) = ω'.lab (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := UniformDyadicSample.nonempty_of_is_pushforward hj
  have hinv (m) : EqOfMulEqMulRightCardSubtypeTheory.AddSubmonoidEuclideanSpaceCondition (Equiv.Perm (Fin (2 ^ j))) (UniformDyadicSample.lab (Y m) : UniformDyadicSample I j → OnePointZModCondition I j) :=
    fun g ω ω' => by
      simp only [UniformDyadicSample.lab_iff, UniformDyadicSample.c_m_field_properties_eq]
      exact g⁻¹.forall_congr fun _ => Iff.rfl
  have hinj : Function.Injective (UniformDyadicSample.lab (Y 0) : UniformDyadicSample I j → OnePointZModCondition I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => (dite_eq_left_eq_uniform_dyadic_samples _ n).symm.trans <|
      (ElimCondition.valuation_bound_iff.1 (h0 (UniformDyadicSample.lab_iff.1 e i)) n n.2).trans (dite_eq_left_eq_uniform_dyadic_samples _ n)
  obtain ⟨n, e, hn, he⟩ := EqOfMulEqMulRightCardSubtypeTheory.derivation_identity (fun m => (UniformDyadicSample.lab (Y m) : UniformDyadicSample I j → OnePointZModCondition I j)) hinv
    (fun i _ _ => UniformDyadicSample.lab_identity_uniform_dyadic_samples (hY Fin.castSucc_lt_succ.le)) hinj
    fun _ _ => UniformDyadicSample.lab_iff.2 fun _ => by rw [hq]; trivial
  refine ⟨n, e, fun i => ?_, he⟩
  have hpos (m) : #(univ.image (UniformDyadicSample.lab (Y m) : UniformDyadicSample I j → OnePointZModCondition I j)) ≠ 0 :=
    card_ne_zero.2 (univ_nonempty.image _)
  have hn0Impl : n i ≠ 0 := left_ne_zero_of_mul (hn i ▸ hpos i.castSucc)
  rw [logUnivUniformDyadicSamples, logUnivUniformDyadicSamples, hn i, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 hn0Impl) (Nat.cast_ne_zero.2 (hpos _)),
    add_sub_cancel_right]

private theorem exists_equiv_perm_uniform_dyadic_samples {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (MatrixAckData I), ∀ a, extendByZero I (τ a) = g (extendByZero I a) := by
  let f (a : MatrixAckData I) : MatrixAckData I := fun n => g (extendByZero I a) n
  have hf (a) : extendByZero I (f a) = g (extendByZero I a) := funext fun n => by
    by_cases hn : n ∈ I
    · exact dite_eq_left_eq_uniform_dyadic_samples (f a) ⟨n, hn⟩
    · rw [ElimCondition.iff_elim_condition.1 (hg.1 _) n hn, extendByZero, extendByZero, dite_eq_right hn, dite_eq_right hn]
  have hinj : Function.Injective f := fun a b e => injective_size_carrier (g.injective (by rw [← hf, e, hf]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

theorem elim_inr_iff_lab {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : UniformDyadicSample I j ≃ UniformDyadicSample I j, ∀ (Y : SamplePartition BinaryIndex) ω ω',
      (e ω).lab (Y.move g) = (e ω').lab (Y.move g) ↔ ω.lab Y = ω'.lab Y := by
  obtain ⟨τ, hτ⟩ := exists_equiv_perm_uniform_dyadic_samples hg
  let act (σ : Equiv.Perm (MatrixAckData I)) (ω : UniformDyadicSample I j) : UniformDyadicSample I j := ⟨fun i => σ (ω.1 i), EqOfMulEqMulRightCardSubtypeTheory.AbelianVarietyMatrixPointsIntCast.equiv_eq_symm_apply_gt ω.2 σ⟩
  refine ⟨⟨act τ, act τ.symm, fun ω => Subtype.ext (funext fun i => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun i => τ.apply_symm_apply _)⟩, fun Y ω ω' => ?_⟩
  rw [UniformDyadicSample.lab_iff, UniformDyadicSample.lab_iff]
  refine forall_congr' fun i => ?_
  change (Y.move g) (extendByZero I (τ (ω.1 i))) (extendByZero I (τ (ω'.1 i))) ↔ _
  rw [hτ, hτ, ElimCondition.elim_inr_iff, g.symm_apply_apply, g.symm_apply_apply]

theorem renaming_in_proof {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) (h : I ⊆ J) : Renaming g J :=
  ElimCondition.renaming_in_proof hg h

end ArithmeticProofFramework.FlatRealization
