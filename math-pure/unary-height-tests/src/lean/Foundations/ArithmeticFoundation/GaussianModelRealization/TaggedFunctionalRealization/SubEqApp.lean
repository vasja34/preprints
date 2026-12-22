-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.ShiftPreorder
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.DirectSumSubmodules
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.AntitoneConstImC

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

theorem LatticeSystem.exists_closeds_mv_polynomial (N : LatticeSystem.{0} ℤ) (h : N.LamInProof) :
    ∃ T : ClosedSubmoduleSystem, Nonempty (N.SubsemiringDep T.toLatticeSystem) :=
  (DepCondition.exists_integral_model DepCondition.antitone_in_proof_algebra_map_submodules).elim fun r => ⟨DepCondition.nontrivialTensorProduct r h, ⟨DepCondition.topEqAlg r h⟩⟩

namespace ClosedSubmoduleSystem
variable {C : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : C.Sub ι}

private theorem app_identity_sub_eq_app (φ : ℝ) : C.scale φ (C.o.pow ι) = C.toLatticeSystem.subShiftPreorder φ ι := C.scale_eq_shift_neg φ ⟨_, C.pow_mem ι⟩

private theorem s_identity_sub_eq_app (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.subInProof φ S = C.subInProof φ S') : S = S' :=
  le_antisymm (s_bound hS hS' fun φ => h φ ▸ le_sup_left) (s_bound hS' hS fun φ => h φ ▸ le_sup_left)

private theorem sub_identity_sub_eq_app (t φ : ℝ) (hS : S ∈ C.C ι) : C.subInProof φ (C.scale t S) = C.scale t (C.subInProof (φ - t) S) :=
  C.scale_sup_scale t φ S hS

private theorem app_identity_sup_eq_left_eq {φ : ℝ} (h : 0 ≤ φ) : C.subInProof φ C.o = C.o := by
  rw [subInProof, app_identity_sub_eq_app, sup_eq_left]
  simpa only [DepCondition.neg_zero_eq, SubmoduleSystem.Sub.n_identity] using DepCondition.antitone_gt (N := C.toLatticeSystem) (ι := Unit) h
end ClosedSubmoduleSystem

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

private theorem LamSubMonoShiftData.valued_le_multiplicative {τ : PreorderMonotoneMonotoneShiftData T} (P : τ.LamSubMonoShiftData) {C : ClosedSubmoduleSystem} (e : P.N.SubsemiringDep C.toLatticeSystem) (l : T) :
    ∃ V ∈ C.C Unit, ∀ φ, e.SubInfinitePlaceBasicTagCases (P.U l ⊔ P.N.subShiftPreorder φ Unit) (C.subInProof φ V) := by
  have self : ∀ φ : ℝ, e.SubInfinitePlaceBasicTagCases (P.U l ⊔ P.N.subShiftPreorder φ Unit) (e.e Unit ⟨_, P.gen.1 (l, φ)⟩).1 :=
    fun φ => ⟨P.gen.1 (l, φ), rfl⟩
  have step : ∀ φ φ' : ℝ, φ ≤ φ' → e.SubInfinitePlaceBasicTagCases (P.U l ⊔ P.N.subShiftPreorder φ Unit)
      ((e.e Unit ⟨_, P.gen.1 (l, φ')⟩).1 ⊔ C.scale φ (C.o.pow Unit)) := fun φ φ' h => by
    have := (self φ').submodule_eq_top (e.subtype_shift φ)
    rwa [sup_assoc, sup_eq_right.2 (DepCondition.antitone_gt h), ← ClosedSubmoduleSystem.app_identity_sub_eq_app] at this
  obtain ⟨V, hV, hIcoInclusion⟩ := C.limit (fun n : ℕ => (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1) (fun n => (self n).z_mod_iff)
    fun n => (self n).isomorphic_impl (step n (n + 1 : ℕ) (Nat.cast_le.2 n.le_succ))
  refine ⟨V, hV, fun φ => ?_⟩
  have := step φ ⌈φ⌉₊ (Nat.le_ceil φ)
  rwa [← hIcoInclusion, sup_assoc, sup_eq_right.2 (ClosedSubmoduleSystem.sub_add_cancel_sub_nonneg_le (Nat.le_ceil φ) ClosedSubmoduleSystem.h_ss_identity_mem)] at this

theorem LamSubMonoShiftData.local_resolution_data_ne_zero_sub_eq_app {τ : PreorderMonotoneMonotoneShiftData T} (P : τ.LamSubMonoShiftData) {C : ClosedSubmoduleSystem} (e : P.N.SubsemiringDep C.toLatticeSystem) :
    Nonempty τ.Real := by
  choose V mem hV using P.valued_le_multiplicative e
  refine ⟨{ C := C, U := V, mem := mem, mono := fun l l' h => ?_, unitInProof := ?_, hEqSubEqApp := fun ϑ l => ?_,
            gen := e.gen (fun p => hV p.1 p.2) P.gen, value := fun φ ρ κ _ _ v l => ?_ }⟩
  · exact ClosedSubmoduleSystem.s_bound (mem l) (mem l') fun φ =>
      le_sup_left.trans ((hV l φ).mono (hV l' φ) (sup_le_sup_right (P.mono h) _))
  · have ho : P.U τ.o = P.N.o.pow Unit := by
      rw [← DepCondition.neg_zero_eq, ← P.unitInProof, neg_zero]
      exact le_antisymm (P.mono (τ.lBoundIsomRelIdentity 0 le_rfl _)) (P.mono (τ.l_bound _))
    refine ClosedSubmoduleSystem.s_identity_sub_eq_app (mem _) (SubmoduleSystem.Sub.n_identity C.o ▸ ClosedSubmoduleSystem.h_ss_identity_mem) fun φ => (hV τ.o φ).isomorphic_impl ?_
    rw [ho, ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.app_identity_sub_eq_app]
    simpa only [SubmoduleSystem.Sub.n_identity] using e.subtype_in_proof.submodule_eq_top (e.subtype_shift (ι := Unit) φ)
  · refine ClosedSubmoduleSystem.s_identity_sub_eq_app (mem _) (C.scale_mem_C _ _ (mem l)) fun φ => (hV _ φ).isomorphic_impl ?_
    have := (hV l (φ - -ϑ)).shift ϑ
    rw [P.shift, show φ - -ϑ - ϑ = φ by ring, ← neg_neg ϑ, ← C.scale_eq_shift_neg] at this
    rw [ClosedSubmoduleSystem.sub_identity_sub_eq_app _ _ (mem l)]
    simpa only [neg_neg] using this
  · have logBoundSubEqApp : ∀ {M : SubmoduleSystem.{0} ℤ} (U : κ → M.Sub Unit) (O : M.Sub Unit),
        (SubmoduleSystem.Sub.isUnitGtElim v fun i => U i ⊔ O) ⊔ O.pow ρ = SubmoduleSystem.Sub.isUnitGtElim v U ⊔ O.pow ρ := fun U O => by
      rw [DepCondition.unfold_univ, sup_assoc]
      exact congrArg _ (sup_eq_right.2 (Finset.sup_le fun i _ => DepCondition.scalar_column_image_bound _ O))
    have := (LatticeSystem.SubsemiringDep.SubInfinitePlaceBasicTagCases.unfold_univ v (fun i => hV (l i) φ) (e.subtype_shift φ)).integral_identity
    simp only [ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.app_identity_sub_eq_app] at this ⊢
    rw [← DepCondition.le_antisymm_univ_identity_eq (ι := ρ), ← DepCondition.le_antisymm_univ_identity_eq (ι := ρ), logBoundSubEqApp, logBoundSubEqApp, DepCondition.le_antisymm_univ_identity_eq, DepCondition.le_antisymm_univ_identity_eq] at this
    rw [this, P.value]

namespace Real
variable {τ} (R : τ.Real)

private theorem le_antisymm_mono_eq_sub_eq_app {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem submodule_system_identity_sub_eq_app {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.scale (φ i) R.C.o) :
    (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.C.subInProof (φ i) (R.U (l i))) = SubmoduleSystem.Sub.isUnitGtElim (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [DepCondition.matrix_eq_inl, h₁, h₂, ClosedSubmoduleSystem.subInProof, DepCondition.unfold_univ, SubmoduleSystem.Sub.n_identity]

private theorem integral_identity_identity_sub_eq_app {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l i)) = R.C.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (ClosedSubmoduleSystem.tendsto_gt_integral_identity hl)
    ((ClosedSubmoduleSystem.tendsto_gt_integral_identity hl').congr fun φ => by rw [R.value, R.value, h])
end Real

theorem Real.sub_eq_app {τ : PreorderMonotoneMonotoneShiftData T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.Action Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hsh : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.scale t (R.U (ψ g l)) := fun g t l => by
    rw [R.le_antisymm_mono_eq_sub_eq_app (shift g _ l), R.hEqSubEqApp, neg_neg]
  have hIcoInclusion : ∀ t φ l, R.C.subInProof (φ + t) (R.C.scale t (R.U l)) = R.C.scale t (R.C.subInProof φ (R.U l)) := fun t φ l => by
    rw [ClosedSubmoduleSystem.sub_identity_sub_eq_app _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.sub_eq_app (fun p : T × ℝ => R.C.subInProof p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.le_antisymm_mono_eq_sub_eq_app (one p.1)]) (fun g h p => by simp only [R.le_antisymm_mono_eq_sub_eq_app (mul g h p.1)])
    (fun g ρ κ _ _ v α hvImpl => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.submodule_system_identity_sub_eq_app v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.hEqSubEqApp, neg_neg, R.unitInProof]
      have e₂ := R.submodule_system_identity_sub_eq_app v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, hsh, R.le_antisymm_mono_eq_sub_eq_app (base g), R.unitInProof]
      rw [e₁, e₂]
      exact R.integral_identity_identity_sub_eq_app _ (e₂ ▸ R.C.toLatticeSystem.submodule_system_membership hvImpl fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toLatticeSystem.submodule_system_membership hvImpl fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.unitInProof, ClosedSubmoduleSystem.app_identity_sup_eq_left_eq le_rfl], fun g => by
      simp only [R.le_antisymm_mono_eq_sub_eq_app (base g), R.unitInProof, ClosedSubmoduleSystem.app_identity_sup_eq_left_eq le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.hEqSubEqApp, neg_neg, hIcoInclusion], fun g => by simp only [hsh, hIcoInclusion]⟩
  refine ⟨a, fun g l => ClosedSubmoduleSystem.s_identity_sub_eq_app (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.subInProof, a.sup g _ (R.mem l) _ (R.C.scale_mem_C _ _ ClosedSubmoduleSystem.h_ss_identity_mem),
    a.scale g _ _ ClosedSubmoduleSystem.h_ss_identity_mem, a.o]
end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
