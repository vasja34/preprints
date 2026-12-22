-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.SubsetConvexHullLast

@[expose] public section

open Finset

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ} {L : ℝ}

def cMFieldPropertiesPartitionProductsAndShiftBounds (x : κ → PartitionPath BinaryIndex) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : SetoidCarrierReflCat κ E (UniformDyadicSample I j)
  | none => ⊥
  | some q => Setoid.ker (UniformDyadicSample.lab (x q.1 q.2))

def cMFieldPropertiesPartitionPaths (R : SetoidCarrierReflCat κ E Ω) (x' : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : SetoidCarrierReflCat κ E (Ω × UniformDyadicSample I j) := fun q =>
  (R q).prod (cMFieldPropertiesPartitionProductsAndShiftBounds (fun _ => x') I E j q)

theorem iff_iff_partition_products_and_shift_bounds {R : SetoidCarrierReflCat κ E Ω} {x' : PartitionPath BinaryIndex} {q} {a b : Ω × UniformDyadicSample I j} :
    cMFieldPropertiesPartitionPaths R x' I j q a b ↔ R q a.1 b.1 ∧ cMFieldPropertiesPartitionProductsAndShiftBounds (fun _ => x') I E j q a.2 b.2 := Iff.rfl

theorem pow_le_log_partition_products_and_shift_bounds (hj : #I ≤ j) : submoduleRatFunc I j * derivMemW j ^ 2 ≤ 2 * Real.log (Fintype.card (MatrixAckData I)) := by
  have := UniformDyadicSample.nonempty_of_is_pushforward hj
  have h1 : Fintype.card (UniformDyadicSample I j) ≤ Fintype.card (MatrixAckData I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : UniformDyadicSample I j => ω.1) Subtype.val_injective).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  have h2 : submoduleRatFunc I j ≤ 2 ^ j * Real.log (Fintype.card (MatrixAckData I)) := by
    refine (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [derivMemW, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : PartitionPath BinaryIndex}

theorem tendsto_gt_log_statement_eq_proof_type (he : CoeffCondition E n e) (hx : x'.IsNonnegativeFiltration) (hE : RenamingConditionUniformDyadicSamples x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : UniformDyadicSample I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', cMFieldPropertiesPartitionProductsAndShiftBounds (fun _ => x') I E j q ω ω' ↔
        ∀ k, inlInrReflCat q ∈ rootIffSubsetConvexHullLast E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * derivMemW j / 2 * Real.log (N k) = ioiLogUniv x' I j := by
  have hmono : Monotone x' := hx.1.elim fun _ h => h.mono
  set Y : Fin (n + 2) → SamplePartition BinaryIndex := Fin.snoc (α := fun _ => SamplePartition BinaryIndex) (fun k => x' (e k)) ⊤ with hY
  have hc (k : Fin (n + 1)) : Y k.castSucc = x' (e k) := Fin.snoc_castSucc ..
  have hl : Y (Fin.last _) = ⊤ := Fin.snoc_last ..
  have hMonotoneIdentity : Monotone Y := fun a b hab => by
    cases b using Fin.lastCases with
    | last => exact hl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      rw [hc, hc]
      exact hmono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h0 : Y 0 ≤ coordinatePartition I := by
    rw [← Fin.castSucc_zero, hc, he.zero, hx.2 0 le_rfl]
    exact bot_le
  obtain ⟨N, fr, hN, hfr⟩ := derivation_identity hj Y hMonotoneIdentity h0 hl
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a, ha⟩) ω ω'
    · exact ⟨fun h k _ => by rw [show ω = ω' from h],
        fun h => fr.injective (funext fun k => h k (inl_mem_root_iff _))⟩
    · obtain ⟨α, rfl⟩ := he.submatrix_identity_restrict ha
      have h1 := hfr α.succ.castSucc ω ω'
      rw [hc] at h1
      refine h1.trans (forall_congr' fun k => imp_congr_left ?_)
      exact (Fin.castSucc_le_castSucc_iff.trans he.mono.le_iff_le.symm).trans (inr_iff_subset_convex_hull_last (a := ⟨_, ha⟩)).symm
  · have h1 := he.abel (fun m => logUnivUniformDyadicSamples (Y m) I j) (by rw [hl, log_univ_eq_zero])
    rw [succ_identity hx.1 e he.mono he.zero (he.image ▸ hE)]
    simp only [← hN] at h1
    simp only [hc] at h1
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem RealDepData.matrix_dep_le_last (C : RealDepData ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω] (R : SetoidCarrierReflCat κ E Ω)
    (hC : InlVleftCondition C.φ j L) (he : CoeffCondition E n e) (hL : 0 < L) (hx : x'.IsNonnegativeFiltration) (hE : RenamingConditionUniformDyadicSamples x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.matrixDepReflCat (cMFieldPropertiesPartitionPaths R x' I j) β = C.matrixDepReflCat R fun i => β i + γ) ∧ L * submoduleRatFunc I j + ioiLogUniv x' I j ≤ γ ∧
      γ ≤ L * submoduleRatFunc I j + ioiLogUniv x' I j + e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixAckData I)) / L := by
  have := UniformDyadicSample.nonempty_of_is_pushforward hj
  obtain ⟨N, fr, hfr, hA⟩ := tendsto_gt_log_statement_eq_proof_type (κ := κ) he hx hE hj
  have hN (k : Fin (n + 1)) : 0 < N k := (fr (Classical.arbitrary _) k).pos
  have differentiableOnEqExp (k : Fin (n + 1)) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hΛ : submoduleRatFunc I j = ∑ k, Real.log (N k) := by
    rw [submoduleRatFunc, Fintype.card_congr fr, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun k _ => by simpa using (hN k).ne']
    simp only [Fintype.card_fin]
  refine ⟨∑ k, C.φ.g (rootIffSubsetConvexHullLast E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · let e' := (Equiv.refl Ω).prodCongr fr.symm
    have := fr.symm.nonempty_congr.2 this
    rw [← C.matrix_dep_identity (R' := fun q => (cMFieldPropertiesPartitionPaths R x' I j q).comap e') e' (fun _ _ _ => Iff.rfl)]
    refine C.matrix_dep_identity_refl_cat R N hN _ (fun _ => inl_mem_root_iff _) (fun q a b => iff_iff_partition_products_and_shift_bounds.trans ?_) β
    simp [e', hfr]
  · rw [hΛ, ← hA, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hC.add_le_root_iff he hL k).1 (differentiableOnEqExp k)]
  · have h1 : ∑ k, C.φ.g (rootIffSubsetConvexHullLast E (e k)) * Real.log (N k) ≤
        L * submoduleRatFunc I j + ioiLogUniv x' I j + (e (Fin.last n) * derivMemW j) ^ 2 / (4 * L) * submoduleRatFunc I j := by
      rw [hΛ, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_right (hC.add_le_root_iff he hL k).2 (differentiableOnEqExp k)]
    have h2 := mul_le_mul_of_nonneg_left (pow_le_log_partition_products_and_shift_bounds hj)
      (by positivity : 0 ≤ e (Fin.last n) ^ 2 / (4 * L))
    have h3 : 0 ≤ e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixAckData I)) / L :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
    have h4 : e (Fin.last n) ^ 2 / (4 * L) * (2 * Real.log (Fintype.card (MatrixAckData I))) =
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixAckData I)) / L / 2 := by
      field_simp
      ring
    have h5 : (e (Fin.last n) * derivMemW j) ^ 2 / (4 * L) * submoduleRatFunc I j =
        e (Fin.last n) ^ 2 / (4 * L) * (submoduleRatFunc I j * derivMemW j ^ 2) := by ring
    linarith

end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
