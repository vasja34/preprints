-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.AntitoneCastSucc
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.ComapSubmodule
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.CastSuccLtLastIntegrableOnConstTheory
variable {I : Finset BinaryIndex} {j : ℕ}

structure CMFieldPropertiesLogCastSuccFinSum (c : MatrixElimInrMonoAntitoneData I) (j : ℕ) (n : Fin c.q → ℕ) where
  e : UniformDyadicSample I j ≃ ∀ i, Fin (n i)
  log : ∀ i, Real.log (n i) = logUnivUniformDyadicSamples (c.Y i.castSucc) I j - logUnivUniformDyadicSamples (c.Y i.succ) I j
  lab : ∀ m ω ω', ω.lab (c.Y m) = ω'.lab (c.Y m) ↔ ∀ i : Fin c.q, m ≤ i.castSucc → e ω i = e ω' i

theorem tendsto_gt_at_top_statement_eq_proof_type (I : Finset BinaryIndex) (Y : SamplePartition BinaryIndex) :
    Tendsto (fun j => logUnivUniformDyadicSamples Y I j / 2 ^ j) atTop (𝓝 (partitionEntropy I Y)) := by
  obtain ⟨C, hC⟩ := elim_inr_bound I
  have hlim : Tendsto (fun j : ℕ => C * ((j + 1) / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))
    simpa [add_div] using (h₁.add h₀).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop #I] with j hj
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [Real.dist_eq, ← mul_div_assoc, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul,
    div_mul_cancel₀ _ hpos.ne', mul_comm (partitionEntropy I Y)]
  exact hC Y j hj

theorem tendsto_gt_log_statement_eq_proof_type (c : MatrixElimInrMonoAntitoneData I) : ∃ n : ℕ → Fin c.q → ℕ, (∀ j, #I ≤ j → Nonempty (CMFieldPropertiesLogCastSuccFinSum c j (n j))) ∧
    ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (c.e i)) := by
  have key : ∀ j, ∃ n : Fin c.q → ℕ, #I ≤ j → Nonempty (CMFieldPropertiesLogCastSuccFinSum c j n) := fun j => by
    by_cases hj : #I ≤ j
    · obtain ⟨n, e, h₁, h₂⟩ := derivation_identity hj c.Y c.mono.monotone c.bot.le c.top
      exact ⟨n, fun _ => ⟨⟨e, h₁, h₂⟩⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using key
  refine ⟨n, hn, fun i => ((tendsto_gt_at_top_statement_eq_proof_type I _).sub (tendsto_gt_at_top_statement_eq_proof_type I _)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop #I] with j hj
  obtain ⟨R⟩ := hn j hj
  rw [R.log, sub_div]

private theorem mul_mem_convex_hull {S : Set EuclideanPlane} {a b w : ℝ} (h0 : 0 ∈ S) (hb : !₂[b * w, 0] ∈ S) (ha : 0 ≤ a)
    (hab : a ≤ b) : !₂[a * w, 0] ∈ convexHull ℝ S := by
  have h := (convex_convexHull ℝ S).smul_mem_of_zero_mem (subset_convexHull ℝ S h0) (subset_convexHull ℝ S hb)
    (t := a / b) ⟨div_nonneg ha (ha.trans hab), div_le_one_of_le₀ hab (ha.trans hab)⟩
  have hmul : a / b * b = a := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [mul_zero, le_antisymm hab ha]
    · exact div_mul_cancel₀ a hb
  convert h using 1
  ext i
  fin_cases i <;> simp [← mul_assoc, hmul]

private theorem mul_eq_zero_statement_eq_proof_type {a w : ℝ} (h : a = 0) : (!₂[a * w, 0] : EuclideanPlane) = 0 := by
  ext i
  fin_cases i <;> simp [h]

namespace CMFieldPropertiesLogCastSuccFinSum
variable {c : MatrixElimInrMonoAntitoneData I} {n : Fin c.q → ℕ} (R : CMFieldPropertiesLogCastSuccFinSum c j n) {x : PartitionPath BinaryIndex} {ξ : Fin c.q → ℝ}
include R

theorem cast_succ_identity_statement_eq_proof_type (m : Fin (c.q + 1)) :
    logUnivUniformDyadicSamples (c.Y m) I j = ∑ i : Fin c.q, if m ≤ i.castSucc then Real.log (n i) else 0 := by
  induction m using Fin.reverseInduction with
  | last =>
    rw [c.top, log_univ_eq_zero]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (Fin.castSucc_lt_last i).not_ge).symm
  | cast k ih =>
    have split : ∀ i : Fin c.q, (if k.castSucc ≤ i.castSucc then Real.log (n i) else 0) =
        (if i = k then Real.log (n i) else 0) + if k.succ ≤ i.castSucc then Real.log (n i) else 0 := fun i => by
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq' univ k,
      ite_eq_left (mem_univ k), R.log, sub_add_cancel]

theorem log_identity_statement_eq_proof_type (h : c.PrimesPminLogPminData x ξ) : ioiLogUniv x I j = derivMemW j / 2 * ∑ i, ξ i * Real.log (n i) := by
  have key : ∀ t ∈ Set.Ioi (0 : ℝ), logUnivUniformDyadicSamples (x t) I j =
      ∑ i, (Set.Iic (ξ i)).indicator (fun _ => Real.log (n i)) t := fun t ht => by
    obtain ⟨m, hm, hi⟩ := h.eq t ht
    rw [hm, R.cast_succ_identity_statement_eq_proof_type]
    exact Finset.sum_congr rfl fun i _ => by simp only [hi, Set.indicator_apply, Set.mem_Iic]
  have hint : ∀ i, Integrable ((Set.Iic (ξ i)).indicator fun _ => Real.log (n i))
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun i => by
    rw [integrable_indicator_iff measurableSet_Iic]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  rw [ioiLogUniv, setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum _ fun i _ => hint i]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le (h.nonneg i), sub_zero, smul_eq_mul]

theorem comap_submodule_flat_evaluations (h : c.PrimesPminLogPminData x ξ) (hx : x.IsFinitelySupportedFiltration) : ((hend n j ξ).comapSubmodule R.e).ZXCondition (cMFieldPropertiesUltrafilterRec I j x) := by
  have hmem : ∀ i, ξ i ≠ 0 → ξ i ∈ singleIdentityUltrafilterRec x := fun i hi =>
    h.e_membership_antitone_cast_succ (single_identity_eqv_eval_iff hx) ((h.nonneg i).lt_of_ne' hi)
  refine ((rec_gt_comap_submodule n j ξ).comap_submodule R.e).eval_distinct (rec_gt_eqv_eval_iff I j x (singleIdentityUltrafilterRec x)) ?_ (neg_le_neg (R.log_identity_statement_eq_proof_type h).le) ?_
  · rintro (_ | i)
    · exact .inl rfl
    · by_cases hi : ξ i = 0
      · exact .inl (mul_eq_zero_statement_eq_proof_type hi)
      · exact .inr ⟨some ⟨ξ i, hmem i hi⟩, rfl⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg R.e (hω none rfl)
    · by_cases hi : ξ i = 0
      · exact congrArg (R.e · i) (hω none (mul_eq_zero_statement_eq_proof_type hi).symm)
      · obtain ⟨m, hm, hle⟩ := h.eq (ξ i) ((h.nonneg i).lt_of_ne' hi)
        have hlab : ω.lab (x (ξ i)) = ω'.lab (x (ξ i)) := hω (some ⟨ξ i, hmem i hi⟩) rfl
        rw [hm] at hlab
        exact (R.lab m ω ω').1 hlab i ((hle i).2 le_rfl)

theorem comap_submodule_statement_eq_proof_type (h : c.PrimesPminLogPminData x ξ) : (cMFieldPropertiesUltrafilterRec I j x).LabConvexHullCondition ((hend n j ξ).comapSubmodule R.e) := by
  classical
  have hMinStrictBound : ∀ t ∈ singleIdentityUltrafilterRec x, 0 < t ∧ ∃ i, ξ i = t := fun t ht => by
    have := mem_filter.1 (e_inclusion h.univ_strict_bound ht)
    exact ⟨this.2, by simpa using this.1⟩
  refine ⟨singleIdentityUltrafilterRec x × Fin c.q, inferInstance, fun p => Option (Fin (n p.2)), inferInstance,
    fun p ω => some (R.e ω p.2), fun p => !₂[min (p.1 : ℝ) (ξ p.2) * derivMemW j, 0], ?_, ?_⟩
  · refine (rec_gt_eqv_eval_iff I j x (singleIdentityUltrafilterRec x)).eval_distinct (((rec_gt_comap_submodule n j ξ).comap_submodule R.e).lab_gt_rec _ _ _) ?_
      (neg_le_neg (R.log_identity_statement_eq_proof_type h).ge) ?_
    · rintro (_ | t)
      · exact .inl rfl
      · obtain ⟨i, hi⟩ := (hMinStrictBound t t.2).2
        exact .inr ⟨.inl (some i), congrArg (fun s => (!₂[s * derivMemW j, 0] : EuclideanPlane)) hi⟩
    · rintro (_ | t) ω ω' hω
      · exact R.e.injective (hω (.inl none) rfl)
      · obtain ⟨m, hm, hle⟩ := h.eq t (hMinStrictBound t t.2).1
        change ω.lab (x t) = ω'.lab (x t)
        rw [hm, R.lab]
        exact fun i hi => Option.some.inj (hω (.inr (t, i))
          (congrArg (fun s => (!₂[s * derivMemW j, 0] : EuclideanPlane)) (min_eq_left ((hle i).1 hi))))
  · rintro ⟨t, i⟩
    refine ⟨{none, some i}, Option.rec (fun ω => some (ω i)) fun i' a => if e : i' = i then some (e ▸ a) else none,
      mul_mem_convex_hull ⟨none, .inl rfl, rfl⟩ ⟨some i, .inr rfl, rfl⟩
        (le_min (hMinStrictBound t t.2).1.le (h.nonneg i)) (min_le_right _ _), fun ω z hz => ?_⟩
    rw [((rec_gt_comap_submodule n j ξ).comap_submodule R.e).x_identity_comap_submodule hz]
    rintro _ (rfl | rfl)
    · rfl
    · exact dite_eq_left rfl

theorem statement_eq_proof_type (h : c.PrimesPminLogPminData x ξ) (hx : x.IsFinitelySupportedFiltration) : ReadCondition (cMFieldPropertiesUltrafilterRec I j x) ((hend n j ξ).comapSubmodule R.e) :=
  ⟨R.comap_submodule_statement_eq_proof_type h, (R.comap_submodule_flat_evaluations h hx).empty_elim⟩

end CMFieldPropertiesLogCastSuccFinSum

section glue
variable {q q' : ℕ}

def linearIndependentIdentity {α : Type} (f : Fin q → α) (g : Fin q' → α) (i : Fin (q + q')) : α := Sum.elim f g (finSumFinEquiv.symm i)

theorem fin_sum_fin_equiv_eq_elim {α : Type} (f : Fin q → α) (g : Fin q' → α) (p : Fin q ⊕ Fin q') :
    linearIndependentIdentity f g (finSumFinEquiv p) = Sum.elim f g p := by rw [linearIndependentIdentity, Equiv.symm_apply_apply]

theorem fin_sum_fin_equiv_surjective_eq (y : ℝ) (f : Fin q → ℝ) (g : Fin q' → ℝ) : y • linearIndependentIdentity f g = linearIndependentIdentity (y • f) (y • g) := by
  funext i
  obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [Pi.smul_apply, fin_sum_fin_equiv_eq_elim] <;> rfl

theorem sum_eq_fin_sum_fin_equiv (φ : Fin (q + q') → ℝ) :
    ∑ i, φ i = ∑ a, φ (finSumFinEquiv (.inl a)) + ∑ b, φ (finSumFinEquiv (.inr b)) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]

variable (n : Fin q → ℕ) (n' : Fin q' → ℕ)

def equivSumPiEquivProdPi : ((∀ i, Fin (n i)) × ∀ i, Fin (n' i)) ≃ ∀ i, Fin (linearIndependentIdentity n n' i) :=
  (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm.trans (Equiv.piCongrLeft' _ finSumFinEquiv)

theorem elim_iff_statement_eq_proof_type (ω ω' : (∀ i, Fin (n i)) × ∀ i, Fin (n' i)) (i : Fin (q + q')) :
    equivSumPiEquivProdPi n n' ω i = equivSumPiEquivProdPi n n' ω' i ↔
      Sum.elim (fun a => ω.1 a = ω'.1 a) (fun b => ω.2 b = ω'.2 b) (finSumFinEquiv.symm i) := by
  change (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω (finSumFinEquiv.symm i) =
    (Equiv.sumPiEquivProdPi fun p => Fin (Sum.elim n n' p)).symm ω' (finSumFinEquiv.symm i) ↔ _
  generalize finSumFinEquiv.symm i = p
  cases p <;> exact Iff.rfl

theorem eqv_comap_submodule (j : ℕ) (ξ : Fin q → ℝ) (finiteIndexInProof : Fin q' → ℝ) :
    ((hend n j ξ).mul (hend n' j finiteIndexInProof)).Eqv ((hend (linearIndependentIdentity n n') j (linearIndependentIdentity ξ finiteIndexInProof)).comapSubmodule (equivSumPiEquivProdPi n n')) := by
  have h₁ := (rec_gt_comap_submodule n j ξ).mul (rec_gt_comap_submodule n' j finiteIndexInProof)
  have h₂ := (rec_gt_comap_submodule (linearIndependentIdentity n n') j (linearIndependentIdentity ξ finiteIndexInProof)).comap_submodule (equivSumPiEquivProdPi n n')
  have hw : ((hend n j ξ).mul (hend n' j finiteIndexInProof)).finsuppStrictBound = (hend (linearIndependentIdentity n n') j (linearIndependentIdentity ξ finiteIndexInProof)).finsuppStrictBound := by
    simp only [MvPolynomialMatrix.mul, hend, sum_eq_fin_sum_fin_equiv (q := q) (q' := q'), fin_sum_fin_equiv_eq_elim, Sum.elim_inl, Sum.elim_inr]
    ring
  have hd : ∀ p, ((hend (linearIndependentIdentity n n') j (linearIndependentIdentity ξ finiteIndexInProof)).comapSubmodule (equivSumPiEquivProdPi n n')).d (some (finSumFinEquiv p)) =
      ((hend n j ξ).mul (hend n' j finiteIndexInProof)).d (p.map some some) := fun p => by
    change (!₂[linearIndependentIdentity ξ finiteIndexInProof (finSumFinEquiv p) * derivMemW j, 0] : EuclideanPlane) = _
    rw [fin_sum_fin_equiv_eq_elim]
    cases p <;> rfl
  refine ⟨h₁.eval_distinct h₂ ?_ hw.le ?_, h₂.eval_distinct h₁ ?_ hw.ge ?_⟩
  · rintro ((_ | a) | (_ | b))
    exacts [.inl rfl, .inr ⟨_, hd (.inl a)⟩, .inl rfl, .inr ⟨_, hd (.inr b)⟩]
  · rintro ((_ | a) | (_ | b)) ω ω' hω
    · exact congrArg Prod.fst ((equivSumPiEquivProdPi n n').injective (hω none rfl))
    · have := (elim_iff_statement_eq_proof_type n n' ω ω' _).1 (hω _ (hd (.inl a)))
      rwa [Equiv.symm_apply_apply] at this
    · exact congrArg Prod.snd ((equivSumPiEquivProdPi n n').injective (hω none rfl))
    · have := (elim_iff_statement_eq_proof_type n n' ω ω' _).1 (hω _ (hd (.inr b)))
      rwa [Equiv.symm_apply_apply] at this
  · rintro (_ | i)
    · exact .inl rfl
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      exact .inr ⟨_, (hd p).symm⟩
  · rintro (_ | i) ω ω' hω
    · exact congrArg (equivSumPiEquivProdPi n n') (Prod.ext (hω (.inl none) rfl) (hω (.inr none) rfl))
    · obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective i
      refine (elim_iff_statement_eq_proof_type n n' ω ω' _).2 ?_
      rw [Equiv.symm_apply_apply]
      have := hω _ (hd p).symm
      cases p <;> exact this

end glue

theorem CMFieldPropertiesLogCastSuccFinSum.exists_comap_submodule_prod_congr {I' : Finset BinaryIndex} {c : MatrixElimInrMonoAntitoneData I} {c' : MatrixElimInrMonoAntitoneData I'} {n : Fin c.q → ℕ} {n' : Fin c'.q → ℕ}
    (R : CMFieldPropertiesLogCastSuccFinSum c j n) (R' : CMFieldPropertiesLogCastSuccFinSum c' j n') {x x' : PartitionPath BinaryIndex} {ξ : Fin c.q → ℝ} {finiteIndexInProof : Fin c'.q → ℝ}
    (h : c.PrimesPminLogPminData x ξ) (h' : c'.PrimesPminLogPminData x' finiteIndexInProof) (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    ∃ e, ReadCondition ((cMFieldPropertiesUltrafilterRec I j x).mul (cMFieldPropertiesUltrafilterRec I' j x')) e ∧
      ReadCondition e ((hend (linearIndependentIdentity n n') j (linearIndependentIdentity ξ finiteIndexInProof)).comapSubmodule ((R.e.prodCongr R'.e).trans (equivSumPiEquivProdPi n n'))) :=
  ⟨_, (R.statement_eq_proof_type h hx).mul (R'.statement_eq_proof_type h' hx'), ((eqv_comap_submodule n n' j ξ finiteIndexInProof).1.comap_submodule (R.e.prodCongr R'.e)).empty_elim,
    ((eqv_comap_submodule n n' j ξ finiteIndexInProof).2.comap_submodule (R.e.prodCongr R'.e)).empty_elim⟩

end ArithmeticProofFramework.FlatRealization.CastSuccLtLastIntegrableOnConstTheory
