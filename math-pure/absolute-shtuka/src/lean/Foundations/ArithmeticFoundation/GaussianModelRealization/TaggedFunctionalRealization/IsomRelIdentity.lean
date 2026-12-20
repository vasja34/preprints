-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.MonoLevel
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Shift

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub GenDirectSumSubmodulesMatrixSubCases

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_identity_isom_rel_identity (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') (Sum.elim U U') = isUnitGtElim v U ⊔ isUnitGtElim v' U' := by
  rw [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem sub_gt_isom_rel_identity (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    isUnitGtElim v (fun i => U i ⊔ U' i) = isUnitGtElim v U ⊔ isUnitGtElim v U' := by
  rw [sub_identity_lattice_systems_and_degrees, sub_identity_lattice_systems_and_degrees, sub_identity_lattice_systems_and_degrees, sub_identity_order_on_submodules]
  exact Sub.sub_direct_sum_submodules _ _ _

theorem product_submodules_unique_gt {v : Matrix ρ κ R} (h : ValuationSubringFintyCondition v) (V : M.Sub Unit) : isUnitGtElim v (fun _ => V) = V.pow ρ := by
  have hpi : pi (fun _ : κ => V) = V.pow (Unit × κ) :=
    a_eq_b fun x => by simp only [submodule_system_iff, aeval_mem_submodule_fix_sub, Prod.forall, Unique.forall_iff]
  obtain ⟨s, hs⟩ := h
  rw [sub_identity_lattice_systems_and_degrees, hpi]
  refine matrix_iff_eq ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩ V
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_unique _)
end SubmoduleSystem.Sub

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] {τ : PreorderMonotoneMonotoneShiftData T}

def ofRealNeTop (τ : PreorderMonotoneMonotoneShiftData T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace SubMonoMonotoneShiftData
variable (R : τ.SubMonoMonotoneShiftData) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def idealMvPowerSeries (φ : ℝ) : R.N.toSubmoduleSystem.Sub Unit := R.U (τ.sh (-φ) τ.o)
def subIsomRelIdentity (p : T × ℝ) : R.N.toSubmoduleSystem.Sub Unit := R.U p.1 ⊔ R.idealMvPowerSeries p.2

theorem add_identity_isom_rel_identity (ϑ sumSubtypeAddSumSubtype : ℝ) (l : T) : R.U (τ.sh sumSubtypeAddSumSubtype (τ.sh ϑ l)) = R.U (τ.sh (ϑ + sumSubtypeAddSumSubtype) l) :=
  le_antisymm (R.mono (τ.addBoundIsomRelIdentity ϑ sumSubtypeAddSumSubtype l).1) (R.mono (τ.addBoundIsomRelIdentity ϑ sumSubtypeAddSumSubtype l).2)

theorem le_antisymm_mono_eq_isom_rel_identity (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.l_bound l)) (R.mono (τ.lBoundIsomRelIdentity 0 le_rfl l))

theorem sub_identity_isom_rel_identity (φ ϑ : ℝ) : R.idealMvPowerSeries (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [add_identity_isom_rel_identity, idealMvPowerSeries, neg_sub, sub_eq_neg_add]

theorem antitone_in_proof_isom_rel_identity : Antitone R.idealMvPowerSeries := fun φ φ' h => by
  have := R.mono (τ.lBoundIsomRelIdentity (φ' - φ) (sub_nonneg.2 h) (τ.sh (-φ') τ.o))
  rwa [← sub_identity_isom_rel_identity, sub_sub_cancel] at this

theorem sub_identity_tagged_functional_realization (ϑ : ℝ) (p : T × ℝ) : R.subIsomRelIdentity (τ.ofRealNeTop ϑ p) = R.U (τ.sh ϑ p.1) ⊔ R.idealMvPowerSeries (p.2 - ϑ) := rfl

theorem zero_sub_neg_neg_eq (ϑ : ℝ) : R.subIsomRelIdentity (τ.ofRealNeTop ϑ (τ.o, 0)) = R.idealMvPowerSeries (-ϑ) := by
  rw [sub_identity_tagged_functional_realization, zero_sub, idealMvPowerSeries, neg_neg, sup_idem]

theorem neg_zero_sup_idem_eq : R.subIsomRelIdentity (τ.o, 0) = R.idealMvPowerSeries 0 := by
  rw [subIsomRelIdentity, idealMvPowerSeries, neg_zero, le_antisymm_mono_eq_isom_rel_identity, sup_idem]

theorem rel_eq_enn_real_matrix {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (isUnitGtElim v (fun i => R.U (l i)) ⊔ (R.idealMvPowerSeries φ).pow ρ) ((R.idealMvPowerSeries φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  rw [← τ.matrix_eq_card_aeval_iff_monotone φ φ' h, ← R.value, ← product_submodules_unique_gt (v := 1) (matrix_iff_gen_direct_sum_submodules.2 ⟨1, one_mul _⟩),
    ← matrix_identity_isom_rel_identity]
  congr 2
  funext i
  cases i <;> rfl

theorem rel_eq_enn_real_isom_rel_identity {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.idealMvPowerSeries φ).pow ρ) ((R.idealMvPowerSeries φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  simpa [isUnitGtElim, τ.value_eq_zero_aeval_iff_monotone] using R.rel_eq_enn_real_matrix h (0 : Matrix ρ Empty ℤ) Empty.elim

theorem rel_eq_enn_real_ideal_mv_power_series {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.idealMvPowerSeries φ) (R.idealMvPowerSeries φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [n_identity] using R.rel_eq_enn_real_isom_rel_identity (ρ := Unit) h

theorem rel_distinct_isom_rel_identity (φ φ' : ℝ) : R.N.rel (R.idealMvPowerSeries φ) (R.idealMvPowerSeries φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · rw [R.rel_eq_enn_real_ideal_mv_power_series h]; exact ENNReal.ofReal_ne_top
  · rw [R.N.rel_eq_zero_of_le (R.antitone_in_proof_isom_rel_identity h)]; exact ENNReal.zero_ne_top

theorem rel_eq_enn_real_enn_real (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.idealMvPowerSeries φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h : ValuationSubringFintyCondition (Matrix.of fun _ _ : Unit => (1 : ℤ)) := ⟨Matrix.of fun _ _ => 1, by simp [Matrix.mul_apply]⟩
  have hvImpl := R.value φ (Matrix.of fun _ _ : Unit => (1 : ℤ)) fun _ => l
  rwa [product_submodules_unique_gt h, n_identity, n_identity] at hvImpl

theorem rel_eq_enn_real_isom_rel_identity_tagged_functional_realization (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (isUnitGtElim v fun i => R.subIsomRelIdentity (τ.ofRealNeTop ϑ (a i))) ((R.idealMvPowerSeries (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v) (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  rw [← τ.sub_identity_aeval_iff_monotone φ ϑ, ← R.value]
  simp only [sub_identity_tagged_functional_realization, sub_gt_isom_rel_identity, ← matrix_identity_isom_rel_identity]
  congr 2
  funext i
  cases i
  exacts [rfl, R.sub_identity_isom_rel_identity _ _]

theorem sub_bound_isom_rel_identity (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.idealMvPowerSeries (φ - ϑ) ≤ R.subIsomRelIdentity (τ.ofRealNeTop ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => (R.antitone_in_proof_isom_rel_identity (sub_le_sub_right h ϑ)).trans le_sup_right

theorem at_top_ne_rel (e : GenDirectSumSubmodulesMatrixSubCases ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.subIsomRelIdentity ∘ τ.ofRealNeTop ϑ)) ((R.idealMvPowerSeries (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, carrierIsomRelIdentity, he⟩ := e.sub_eq_submodule_system.{0}
  have hspanImpl : ∀ {μ : Type} [Fintype μ] (v : Matrix μ (Unit × Fin n) ℤ), ∃ c : ℝ → ℝ, ∀ ϑ φ,
      R.N.rel ((Sub.pi fun j => R.subIsomRelIdentity (τ.ofRealNeTop ϑ (a j))).map v) ((R.idealMvPowerSeries (φ - ϑ)).pow μ) = ENNReal.ofReal (c φ) :=
    fun v => ⟨_, fun ϑ φ => (congrArg (R.N.rel · _) (sub_identity_lattice_systems_and_degrees (fun j i => v j ((), i)) _).symm).trans
      (R.rel_eq_enn_real_isom_rel_identity_tagged_functional_realization ϑ φ _ a)⟩
  obtain ⟨c, hc⟩ := hspanImpl (Matrix.fromRows k p)
  obtain ⟨c', hc'⟩ := hspanImpl k
  refine ⟨fun φ => ENNReal.ofReal (c φ) - ENNReal.ofReal (c' φ), fun ϑ => ?_⟩
  refine (eventually_all.2 fun j => R.sub_bound_isom_rel_identity ϑ (a j)).mono fun φ hφ =>
    ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hle : (R.idealMvPowerSeries (φ - ϑ)).pow (Unit × Fin n) ≤ Sub.pi fun j => R.subIsomRelIdentity (τ.ofRealNeTop ϑ (a j)) :=
    fun x hx => submodule_system_iff.2 fun j => hφ j (aeval_mem_submodule_fix_sub.1 hx ((), j))
  have h := R.N.rel_identity_gen_direct_sum_submodules carrierIsomRelIdentity hle
  rw [hc, hc'] at h
  rw [he]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans h.symm)

theorem rel_identity_isom_rel_identity (ϑ sumSubtypeAddSumSubtype : ℝ) (e e' : GenDirectSumSubmodulesMatrixSubCases ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.subIsomRelIdentity ∘ τ.ofRealNeTop ϑ)) (e'.eval (R.subIsomRelIdentity ∘ τ.ofRealNeTop ϑ)) =
      R.N.rel (e.eval (R.subIsomRelIdentity ∘ τ.ofRealNeTop sumSubtypeAddSumSubtype)) (e'.eval (R.subIsomRelIdentity ∘ τ.ofRealNeTop sumSubtypeAddSumSubtype)) := by
  classical
  obtain ⟨c, hc⟩ := R.at_top_ne_rel e
  obtain ⟨c', hc'⟩ := R.at_top_ne_rel (.elimFromRows 1 e e')
  have key : ∀ ϑ, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.subIsomRelIdentity ∘ τ.ofRealNeTop ϑ)) (e'.eval (R.subIsomRelIdentity ∘ τ.ofRealNeTop ϑ)) = c φ - c' φ := fun ϑ => by
    filter_upwards [hc ϑ, hc' ϑ, (GenDirectSumSubmodulesMatrixSubCases.elimFromRows 1 e e').eval_bound_in_proof_tagged_functional_realization (U := fun _ => R.subIsomRelIdentity ∘ τ.ofRealNeTop ϑ)
      (R.sub_bound_isom_rel_identity ϑ)] with φ h h' hle
    rw [eval, Sub.comap_one] at h' hle
    rw [← h.2, R.N.rel_add hle inf_le_left, h'.2, ENNReal.add_sub_cancel_right h'.1, R.N.rel_inf]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key sumSubtypeAddSumSubtype)).exists
  rw [h, h']

theorem sub_zero_eq (p : T × ℝ) : R.subIsomRelIdentity (τ.ofRealNeTop 0 p) = R.subIsomRelIdentity p := by
  rw [sub_identity_tagged_functional_realization, le_antisymm_mono_eq_isom_rel_identity, sub_zero, subIsomRelIdentity]

def isomRelIdentity : SubIsomFinIsomData R.N (T × ℝ) where
  U := R.subIsomRelIdentity
  o := (τ.o, 0)
  σ := τ.ofRealNeTop
  isom s _ _ e e' := by
    rw [R.rel_identity_isom_rel_identity s 0, show R.subIsomRelIdentity ∘ τ.ofRealNeTop 0 = R.subIsomRelIdentity from funext R.sub_zero_eq]
  hAddIdentityIsomRelIdentity s t p := by
    simp only [subIsomRelIdentity, ofRealNeTop, add_identity_isom_rel_identity, sub_sub, add_comm s t]
  hEqIsomRelIdentity := R.sub_zero_eq
  fin p := by
    rw [neg_zero_sup_idem_eq]
    refine ⟨ne_top_of_le_ne_top ?_ (by simpa [subIsomRelIdentity] using R.N.rel_bound_ideal_mv_power_series (R.U p.1) (R.idealMvPowerSeries 0) (R.idealMvPowerSeries p.2) (R.idealMvPowerSeries 0)),
      ne_top_of_le_ne_top (R.rel_distinct_isom_rel_identity 0 p.2) (R.N.rel_bound _ le_sup_right)⟩
    exact ENNReal.add_ne_top.2 ⟨R.rel_eq_enn_real_enn_real 0 p.1 ▸ ENNReal.ofReal_ne_top, R.rel_distinct_isom_rel_identity _ _⟩
  chain s hs p := sup_le_sup (R.mono (τ.lBoundIsomRelIdentity s hs _)) (R.antitone_in_proof_isom_rel_identity (sub_le_self _ hs))
  hRelEqENNReal s hs := by rw [zero_sub_neg_neg_eq, neg_zero_sup_idem_eq, R.rel_eq_enn_real_ideal_mv_power_series (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem at_top_gt_isom_rel_identity (p : T × ℝ) : R.N.CondSuccCondition atTop (fun _ => R.subIsomRelIdentity p) fun φ : ℝ => R.idealMvPowerSeries (-φ) := by
  refine MeasuredSubmoduleSystem.CondSuccCondition.deg_bound_in_proof ?_ (.lam_in_proof_left_mem_icc_dist_comm ((eventually_ge_atTop (-p.2)).mono fun φ h => R.antitone_in_proof_isom_rel_identity (neg_le.1 h)))
  simpa only [MeasuredSubmoduleSystem.CondSuccCondition, rel_eq_enn_real_enn_real, ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.tendsto_ofReal ((τ.tendsto_gt_at_bot p.1).comp tendsto_neg_atTop_atBot)

theorem pow_dvd_ideal : R.isomRelIdentity.finRelDistinct.LamInProof := by
  refine R.isomRelIdentity.pow_dvd_ideal (fun p => ?_) fun p => .lam_in_proof_left_mem_icc_dist_comm ((eventually_ge_atTop p.2).mono fun φ h => ?_)
  · simpa only [isomRelIdentity, zero_sub_neg_neg_eq] using R.at_top_gt_isom_rel_identity p
  · simp only [isomRelIdentity, zero_sub_neg_neg_eq, neg_neg]
    exact (R.antitone_in_proof_isom_rel_identity h).trans le_sup_right

theorem neg_neg_eq (φ : ℝ) (ρ : Type) [Fintype ρ] : R.isomRelIdentity.finRelDistinct.subShiftPreorder φ ρ = (R.idealMvPowerSeries φ).pow ρ := by
  refine (R.isomRelIdentity.neg_neg_eq φ ρ).trans (congrArg (pow ρ) ?_)
  simp only [isomRelIdentity, zero_sub_neg_neg_eq, neg_neg]

theorem integral_identity_eq_card (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.isomRelIdentity.finRelDistinct.logIndex (isUnitGtElim v (fun i => R.U (l i)) ⊔ (R.idealMvPowerSeries φ).pow ρ) = τ.r φ v l - Fintype.card ρ * φ := by
  set S := isUnitGtElim v (fun i => R.U (l i)) ⊔ (R.idealMvPowerSeries φ).pow ρ
  set ψ := max φ 0
  have hφ : φ ≤ ψ := le_max_left _ _
  have h₀ : 0 ≤ ψ := le_max_right _ _
  have hle : (R.idealMvPowerSeries ψ).pow ρ ≤ S ⊓ (R.idealMvPowerSeries 0).pow ρ :=
    le_inf ((span_bound_left (R.antitone_in_proof_isom_rel_identity hφ)).trans le_sup_right) (span_bound_left (R.antitone_in_proof_isom_rel_identity h₀))
  have h₁ := (R.rel_eq_enn_real_matrix hφ v l).symm.trans (R.N.rel_add hle inf_le_left)
  have h₂ := (R.rel_eq_enn_real_isom_rel_identity h₀).symm.trans (R.N.rel_add hle inf_le_right)
  rw [R.N.rel_inf] at h₁
  rw [inf_comm S, R.N.rel_inf, inf_comm] at h₂
  obtain ⟨f₁, f⟩ := ENNReal.add_ne_top.1 (h₁ ▸ ENNReal.ofReal_ne_top)
  obtain ⟨f₂, -⟩ := ENNReal.add_ne_top.1 (h₂ ▸ ENNReal.ofReal_ne_top)
  have e₁ := congrArg ENNReal.toReal h₁
  have e₂ := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add f₁ f, ENNReal.toReal_ofReal
    (add_nonneg (τ.value_nonneg_mono_level φ v l) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hφ)))] at e₁
  rw [ENNReal.toReal_add f₂ f, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h₀))] at e₂
  change (R.N.rel S ((R.subIsomRelIdentity (τ.o, 0)).pow ρ)).toReal - (R.N.rel ((R.subIsomRelIdentity (τ.o, 0)).pow ρ) S).toReal = _
  rw [neg_zero_sup_idem_eq]
  linarith
end SubMonoMonotoneShiftData
end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
