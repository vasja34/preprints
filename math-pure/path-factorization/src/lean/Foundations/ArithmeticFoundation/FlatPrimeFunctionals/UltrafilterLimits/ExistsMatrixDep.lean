-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionProductsAndShiftBounds
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.UniformSampleSplitting
public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.Local

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset BinaryIndex} {j : ℕ} {L : ℝ}

private theorem lab_iff_exists_matrix_dep (Y : SamplePartition BinaryIndex) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : UniformDyadicSample I j) :
    (g • ω).lab Y = (g • ω').lab Y ↔ ω.lab Y = ω'.lab Y := by
  rw [UniformDyadicSample.lab_identity_partition_paths, UniformDyadicSample.lab_identity_partition_paths]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (g i), fun h => by rw [h]⟩

private theorem finrank_bound_iff_exists_matrix_dep (h : I ⊆ J) (h' : I' ⊆ J) (hJImpl : J ⊆ I ∪ I') (hE : ∀ a ∈ E, 0 < a)
    {x : κ → PartitionPath BinaryIndex} {x' : PartitionPath BinaryIndex} (hx : ∀ i, (x i).IsFiltrationOn I) (hx' : x'.IsFiltrationOn I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : UniformDyadicSample J j) :
    cMFieldPropertiesPartitionPaths (cMFieldPropertiesPartitionProductsAndShiftBounds x I E j) x' I' j q (g • a.restrict h, g' • a.restrict h') (g • b.restrict h, g' • b.restrict h') ↔
      cMFieldPropertiesPartitionProductsAndShiftBounds (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t, ht⟩
  · refine ⟨fun ⟨h1, h2⟩ => UniformDyadicSample.injective_in_proof_triv h h' hJImpl (Prod.ext ?_ ?_), fun hab => ?_⟩
    · exact MulAction.injective g h1
    · exact MulAction.injective g' h2
    · rw [show a = b from hab]
  · have h0 := hE t ht
    refine ((lab_iff_exists_matrix_dep ..).and (lab_iff_exists_matrix_dep ..)).trans
      ((UniformDyadicSample.lab_iff_finrank_bound h h' ((hx i).pos t h0) (hx'.pos t h0) a b).symm.trans ?_)
    rw [← show (x i).add x' t = x i t ⊓ x' t from ite_eq_right h0.not_ge]
    rfl

private theorem log_bound_exists_matrix_dep {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi) (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 0 < 1 / k := by positivity
  have hu' : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have hAddLePmin : 2 / k = 2 * (1 / k) := by ring
  have hp : 0 < (1 - 1 / k) * m * A := mul_pos (mul_pos (by linarith) hm) hA
  have hlo : 0 < lo := (mul_pos_iff_of_pos_right hB).1 (hp.trans_le h1)
  have h3 := Real.log_le_log hp h1
  have h4 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by positivity) hA.ne', Real.log_mul (by positivity) hm.ne', Real.log_mul hhi.ne' hB.ne'] at h4
  rw [Real.log_mul (left_ne_zero_of_mul hp.ne') hA.ne', Real.log_mul (by linarith) hm.ne',
    Real.log_mul hlo.ne' hB.ne'] at h3
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / k by positivity)
  have h6Impl := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - 1 / k by linarith)
  have h7 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  constructor <;> linarith

private theorem union_bound (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : CoeffCondition E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : PartitionPath BinaryIndex, LocalImpl (I ∪ I') E x → LocalImpl (I ∪ I') E x' →
      x.IsFiltrationOn I → x'.IsFiltrationOn I' → ioiLogUniv (x.add x') (I ∪ I') j ≤ ioiLogUniv x I j + ioiLogUniv x' I' j ∧
        ioiLogUniv x I j + ioiLogUniv x' I' j ≤ ioiLogUniv (x.add x') (I ∪ I') j + K * (derivMemW j * (j + 1)) := by
  obtain ⟨C, hC⟩ := subring_le_log_univ I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.value_nonneg_labelled_tensor (Fin.last n); positivity, fun j hj x x' hx hx' h h' => ?_⟩
  have hsum {y : PartitionPath BinaryIndex} (hy : LocalImpl (I ∪ I') E y) := succ_identity hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hstepImpl (α : Fin n) : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he.mono.monotone α.castSucc_le_succ)
  have hpos (α : Fin n) : 0 < e α.succ := he.zero ▸ he.mono (Fin.succ_pos α)
  have hlab (α : Fin n) := hC j hj _ _ (h.pos _ (hpos α)) (h'.pos _ (hpos α))
  have haddImpl (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) := ite_eq_right (hpos α).not_ge
  have hw : 0 ≤ derivMemW j / 2 := by have := value_nonneg_subset_convex_hull_last j; positivity
  have hK : e (Fin.last n) * |C| / 2 * (derivMemW j * (j + 1)) =
      derivMemW j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
    rw [← sum_mul, he.range_identity_subset_convex_hull_last]
    ring
  simp only [hsum (local_in_proof hx hx'), hsum hx, hsum hx', hK, haddImpl, ← mul_add, ← sum_add_distrib]
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hlab α).1 (hstepImpl α)) hw,
    mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((hlab α).2.trans ?_) (hstepImpl α)) hw⟩
  gcongr
  exact le_abs_self C

theorem exists_matrix_dep_ultrafilter_limits [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → PartitionPath BinaryIndex} {x' : PartitionPath BinaryIndex}
    (hx : ∀ i, LocalImpl (I ∪ I') E (x i)) (hx' : LocalImpl (I ∪ I') E x') (h : ∀ i, (x i).IsFiltrationOn I) (h' : x'.IsFiltrationOn I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : RealDepData ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L → InlVleftCondition C.φ j L →
      |(C.matrixDepReflCat (cMFieldPropertiesPartitionProductsAndShiftBounds (fun i => (x i).add x') (I ∪ I') E j) fun i => β i - ioiLogUniv ((x i).add x') (I ∪ I') j) -
        C.matrixDepReflCat (cMFieldPropertiesPartitionProductsAndShiftBounds x I E j) fun i => β i - ioiLogUniv (x i) I j + L * (submoduleRatFunc (I ∪ I') j - submoduleRatFunc I j)| ≤
      L * (2 / 2 ^ j) + K * (derivMemW j * (j + 1)) + K' / L := by
  classical
  obtain ⟨n, e, he⟩ := strict_mono_eq_univ hx'.2.2.1
  obtain ⟨K, hK, submoduleSpanExistsMatrixDep⟩ := union_bound hd he
  obtain ⟨c, hc⟩ := equiv_lt_card (subset_union_left (s₁ := I)) subset_union_right hd subset_rfl
  set Y := e (Fin.last n)
  have hY : 0 ≤ Y := he.value_nonneg_labelled_tensor _
  refine ⟨K + Y * c, Y ^ 2 * Real.log (Fintype.card (MatrixAckData I')), fun j L C β hj hL hC => ?_⟩
  obtain ⟨m, lo, hi, g, hlo, hm, h1, h2, hcountImpl⟩ := hc j hj
  have hj' : #(I ∪ I') ≤ j := by omega
  have hCardLeCardIdentity : #I ≤ j := (card_le_card subset_union_left).trans hj'
  have hCardLeCardIdentityExistsMatrixDep : #I' ≤ j := (card_le_card subset_union_right).trans hj'
  have := UniformDyadicSample.nonempty_of_is_pushforward hj'
  have := UniformDyadicSample.nonempty_of_is_pushforward hCardLeCardIdentity
  have := UniformDyadicSample.nonempty_of_is_pushforward hCardLeCardIdentityExistsMatrixDep
  have hw := value_nonneg_subset_convex_hull_last j
  have hHcountIdentity := hcountImpl (Classical.arbitrary _) (Classical.arbitrary _)
  have hm0 : 0 < m := (hlo.trans_le hHcountIdentity.1).trans_le ((card_filter_le ..).trans_eq (by simp))
  have hhi : 0 < hi := hlo.trans_le (hHcountIdentity.1.trans hHcountIdentity.2)
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hcard (I : Finset BinaryIndex) [Nonempty (UniformDyadicSample I j)] : (0 : ℝ) < Fintype.card (UniformDyadicSample I j) := by
    exact_mod_cast Fintype.card_pos
  have hk : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by omega)
  obtain ⟨hScIdentityExistsMatrixDep, hLtOfLtOfLeIdentityExistsMatrixDep⟩ := log_bound_exists_matrix_dep hk (by exact_mod_cast hm0) (by exact_mod_cast hhi) (hcard _)
    (mul_pos (hcard _) (hcard _)) h1 h2
  rw [Real.log_mul (hcard _).ne' (hcard _).ne', ← submoduleRatFunc, ← submoduleRatFunc, ← submoduleRatFunc] at hScIdentityExistsMatrixDep hLtOfLtOfLeIdentityExistsMatrixDep
  have hLogIdentityExistsMatrixDep : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have logExistsMatrixDep : Real.log m ≤ c * (j + 1) := by
    refine (Real.log_le_log (by exact_mod_cast hm0) (Nat.cast_le.2 hm)).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    have : j * Real.log 2 ≤ j * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    gcongr
    linarith
  have hSubgroupZModEqSubmodule : Y * derivMemW j * Real.log m ≤ Y * c * (derivMemW j * (j + 1)) :=
    (mul_le_mul_of_nonneg_left logExistsMatrixDep (by positivity)).trans_eq (by ring)
  have huniv := mul_le_mul_of_nonneg_right (hC.univ_le_last he hL) hLogIdentityExistsMatrixDep
  have hbase := mul_le_mul_of_nonneg_right (hC.last_bound he) hLogIdentityExistsMatrixDep
  have hMulLeMulOfNonnegLeftIdentityExistsMatrixDep := mul_le_mul_of_nonneg_left hScIdentityExistsMatrixDep hL.le
  have hMulLeMulOfNonnegLeftIdentityUltrafilterLimits := mul_le_mul_of_nonneg_left hLtOfLtOfLeIdentityExistsMatrixDep hL.le
  have hτ := fun c => finrank_bound_iff_exists_matrix_dep subset_union_left subset_union_right subset_rfl he.a_identity h h' (g c).1 (g c).2
  have ht' (a b) (hab : cMFieldPropertiesPartitionPaths (cMFieldPropertiesPartitionProductsAndShiftBounds x I E j) x' I' j none a b) : a = b := Prod.ext hab.1 hab.2
  have hlowImpl := C.matrix_dep_bound_algebra_map_identity _ hτ ht' hlo (fun p => by convert (hcountImpl p.1 p.2).1)
    fun i => β i - ioiLogUniv ((x i).add x') (I ∪ I') j - C.φ.g univ * Real.log m
  have complexExistsMatrixDep := C.matrix_dep_bound _ hτ (fun _ _ hab => hab) ht' (fun p => by convert (hcountImpl p.1 p.2).2)
    fun i => β i - ioiLogUniv ((x i).add x') (I ∪ I') j - C.φ.g (topIdentity E) * Real.log m
  obtain ⟨γ, hγ, hSubMemIdealExistsMatrixDep, vecMulVecInProof⟩ := C.matrix_dep_le_last (cMFieldPropertiesPartitionProductsAndShiftBounds x I E j) hC he hL hx'.1 hx'.2.2 hCardLeCardIdentityExistsMatrixDep
  simp only [sub_add_cancel, hγ, hC.top_identity_eq_root_iff he hL] at hlowImpl complexExistsMatrixDep
  have e1 : 0 ≤ L * (2 / 2 ^ j) := by positivity
  have e2 : 0 ≤ K * (derivMemW j * (j + 1)) := by positivity
  have e3Impl : 0 ≤ Y * c * (derivMemW j * (j + 1)) := by positivity
  have e4 : 0 ≤ Y ^ 2 * Real.log (Fintype.card (MatrixAckData I')) / L :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨complexExistsMatrixDep.trans (C.matrix_dep_bound_padic_tensor_valuations _ (by linarith) fun i => ?_),
    (C.matrix_dep_bound_padic_tensor_valuations _ (by linarith) fun i => ?_).trans (add_le_add_left hlowImpl _)⟩
  · linarith [(submoduleSpanExistsMatrixDep j hj' _ _ (hx i) hx' (h i) h').2]
  · linarith [(submoduleSpanExistsMatrixDep j hj' _ _ (hx i) hx' (h i) h').1]

end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
