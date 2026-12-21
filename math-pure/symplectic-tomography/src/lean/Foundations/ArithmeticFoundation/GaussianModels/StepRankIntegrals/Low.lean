-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntervalIntegralHanti
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.Local

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SupCommLeSupOfLeLeftTheory
open SubmoduleSystem SubmoduleSystem.Sub

section Closed
variable {T : ClosedSubmoduleSystem} {ρ : Type} [Fintype ρ]

theorem scalar_column_image_membership (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.columnImage v ∈ T.C ρ := T.map_mem_C _ U h

theorem h_ss_identity_mem : T.o ∈ T.C Unit := by
  have h : T.o.pow Unit ∈ T.C Unit := ClosedSubmoduleSystem.h_ss_identity_mem
  rwa [n_identity] at h

theorem scalar_column_image_identity_scalar_column_image_le_s (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.scale t (U.columnImage v) = (T.scale t U).columnImage v := ClosedSubmoduleSystem.map_matrix_eq_units t _ h

theorem rel_identity_low {P P' V : T.Sub ρ} (hP : T.IsPure P) (hP' : T.IsPure P') (hV : V ∈ T.C ρ) (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hValuePosLimConstAddLe : 0 ≤ ϑ) : T.rel P' (T.subInProof ϑ (P ⊔ V)) =
      T.rel (T.scale φ P') (P ⊔ (T.scale φ V ⊔ T.scale (φ + ϑ) (T.o.pow ρ))) := by
  have ho : T.o.pow ρ ∈ T.C ρ := ClosedSubmoduleSystem.h_ss_identity_mem
  have hLeSupOfLeRight := T.scale_mem_C ϑ _ ho
  have hIntermediateFieldIdentity : P ⊔ V ∈ T.C ρ := (T.C ρ).sup_mem hP.1 hV
  have hX : T.scale φ V ⊔ T.scale (φ + ϑ) (T.o.pow ρ) ≤ T.scale φ (T.o.pow ρ) :=
    sup_le ((ClosedSubmoduleSystem.monotone_in_proof φ hV ho).2 hVo) (ClosedSubmoduleSystem.sub_add_cancel_sub_nonneg_le (by linarith) ho)
  have e : (P ⊔ (T.scale φ V ⊔ T.scale (φ + ϑ) (T.o.pow ρ))) ⊓ T.scale φ (T.o.pow ρ) = T.scale φ (T.subInProof ϑ (P ⊔ V)) := by
    rw [sup_comm P, sup_inf_assoc_of_le _ hX, hP.2.2 φ hφ, ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.sup_mem_hs_eq φ hIntermediateFieldIdentity hLeSupOfLeRight,
      ClosedSubmoduleSystem.sup_mem_hs_eq φ hP.1 hV, ClosedSubmoduleSystem.single_eq_mul φ ϑ ho]
    ac_rfl
  have hle : T.scale φ P' ≤ T.scale φ (T.o.pow ρ) := (ClosedSubmoduleSystem.monotone_in_proof φ hP'.1 ho).2 hP'.2.1
  have hIcoInclusion : T.subInProof ϑ (P ⊔ V) ∈ T.C ρ := (T.C ρ).sup_mem hIntermediateFieldIdentity hLeSupOfLeRight
  rw [← ClosedSubmoduleSystem.rel_eq_enn_real φ hP'.1 hIcoInclusion, ← e]
  refine T.toMeasuredSubmoduleSystem.rel_identity_anti ?_
  rw [inf_comm _ (T.scale φ (T.o.pow ρ)), ← inf_assoc, inf_eq_left.2 hle]

def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.scale (ϑ * ((i : ℕ) + 1)) (V i)) ⊔ T.scale (ϑ * (n + 1)) (T.o.pow ρ)

theorem rel_bound_low {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.IsPure (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ) (hAddBoundLow : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (hValuePosLimConstAddLe : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.scale (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.subInProof ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ T.C ρ := ClosedSubmoduleSystem.h_ss_identity_mem
  have hVo : ∀ i, V i ≤ T.o.pow ρ := fun i => (hAddBoundLow i).trans (hP _).2.1
  set N := low (P 0) V ϑ with hN
  let A : ℕ → T.Sub ρ := fun k => N ⊔ (Finset.range (k + 1)).sup fun i => T.scale (ϑ * i) (P i)
  have hA : Monotone A := fun k k' h =>
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) N
  have up : ∀ i : Fin n, A i ≤ P i ⊔ (T.scale (ϑ * ((i : ℕ) + 1)) (V i) ⊔
      T.scale (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ)) := fun i => by
    have signIdentity : ∀ m : ℕ, (i : ℕ) < m → T.scale (ϑ * (m + 1)) (T.o.pow ρ) ≤ T.scale (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ) :=
      fun m hm => ClosedSubmoduleSystem.sub_add_cancel_sub_nonneg_le (by
        have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
        nlinarith) ho
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i i.1.zero_le i.2.le)) (Finset.sup_le fun k _ => ?_))
      (le_sup_of_le_right (le_sup_of_le_right (signIdentity n i.2)))) (Finset.sup_le fun k hk => le_sup_of_le_left ?_)
    · rcases lt_trichotomy k i with h | rfl | h
      · exact le_sup_of_le_left ((T.scale_le _ (by positivity) _ (hV k)).trans ((hAddBoundLow k).trans (mono _ _ h i.2.le)))
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right (le_sup_of_le_right (((ClosedSubmoduleSystem.monotone_in_proof _ (hV k) ho).2 (hVo k)).trans (signIdentity k h)))
    · exact (T.scale_le _ (by positivity) _ (hP k).1).trans
        (mono k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.2.le)
  have term : ∀ i : Fin n, T.rel (P (i + 1)) (T.subInProof ϑ (P i ⊔ V i)) ≤ T.rel (A (i + 1)) (A i) := fun i => by
    rw [rel_identity_low (hP i) (hP (i + 1)) (hV i) (hVo i) (φ := ϑ * ((i : ℕ) + 1)) (by positivity) hValuePosLimConstAddLe]
    refine (T.toMeasuredSubmoduleSystem.rel_bound _ (up i)).trans (T.toMeasuredSubmoduleSystem.rel_bound_enn_real (le_sup_of_le_right ?_) _)
    have h := Finset.le_sup (f := fun k : ℕ => T.scale (ϑ * k) (P k)) (Finset.self_mem_range_succ (i + 1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc _ ≤ ∑ i : Fin n, T.rel (A (i + 1)) (A i) := Finset.sum_le_sum fun i _ => term i
    _ = T.rel (A n) (A 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (A (i + 1)) (A i)), range_eq_rel T.toMeasuredSubmoduleSystem hA]
    _ ≤ T.rel (N ⊔ B) N := (T.toMeasuredSubmoduleSystem.rel_bound _ le_sup_left).trans <| T.toMeasuredSubmoduleSystem.rel_bound_enn_real
      (sup_le_sup_left (Finset.sup_le fun k hk => hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) N) N
    _ = _ := T.toMeasuredSubmoduleSystem.rel_sup_left B N

theorem grp_over_bound_low {M : FiniteMassSubmoduleSystem.{0} ℚ} (b : SpecializationData M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.specialize U).columnImage v ≤ b.specialize (U.columnImage fun j => (v j : ℚ)) := b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : PowerInvariantGaussianModel} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem rep_deg_gt {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) : Z.J s = jd s.v (fun i => Z.F (s.x i)) s.β :=
  (Z.rep.deg s hs).symm.trans (dite_eq_left_of_fintype_gt Z.F s)

include hℓ in
theorem grp_over_eq_enn_real {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.scale (-a) (D.specializationData.specialize (subSubUZero s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (isUnitGtElim s.v fun i => D.R.T.scale (-s.β i) (D.R.U (s.x i))) = ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have hvImpl : GaussianRealCondition s.v := hs.2
  have hrk : (fun a => D.R.T.localRank (D.specializationData.specialize (subSubUZero s.v (fun i => Z.F (s.x i)) s.β a)) -
      if a < 0 then (Fintype.card ρ : ℝ) else 0) = stepCard s.v (fun i => Z.F (s.x i)) s.β :=
    funext fun a => by rw [step_identity_bot_lt_step, (D.specializationData.pure _).2]
  obtain ⟨B, hAlgebraMapIdentityLow, hB, hvol⟩ := ClosedSubmoduleSystem.range_eq_card
    (A := fun a => D.specializationData.specialize (subSubUZero s.v (fun i => Z.F (s.x i)) s.β a)) (fun a => (D.specializationData.pure _).1)
    (fun _ _ h => D.specializationData.specialize.monotone (antitone_in_proof_inr_bound_bound s.v (fun i => Z.F (s.x i)) s.β h))
    (by rw [hrk]; exact integrable_in_proof_integral_congr_ae_of_forall_eq Z.rep.mass hvImpl _ _)
  have hupImpl := fun a => hB.2.1 _ ⟨a, rfl⟩
  have presheafLow : ∀ i, D.R.U (s.x i) ∈ D.R.T.L Unit := fun i => D.R.f_membership_mem (hs.1 i)
  have hn := D.R.T.toLatticeSystem.submodule_system_membership (matrix_mul_apply_scalar_column_image_le_s hvImpl) fun i => ClosedSubmoduleSystem.h_s_tendsto_mem (-s.β i) (presheafLow i)
  have hle : (isUnitGtElim s.v fun i => D.R.T.scale (-s.β i) (D.R.U (s.x i))) ≤ B := atom_bound fun i => by
    have hU := D.R.T.L_le_C _ (presheafLow i)
    have hsup := D.R.range_gt_antitone_scaling aeval_iff_imp_map (Z.model.let_ib_gt hℓ).b_gt (Z.hx_model hℓ D.R) (hs.1 i)
    have hB' := D.R.T.scale_mem_C (s.β i) _ hB.1
    have h₁ : D.R.U (s.x i) ≤ D.R.U (s.x i) ⊓ (D.R.T.scale (s.β i) B).comap (Matrix.of fun j _ => s.v j i) := by
      refine hsup.2.2 _ (D.R.T.inf_comap_mem_C _ _ hU _ hB') ?_
      rintro _ ⟨a, rfl⟩
      refine le_inf (hsup.2.1 _ ⟨a, rfl⟩) (comap_submodule_iff.1 ?_)
      have hb := (D.specializationData.pure ((Z.F (s.x i)).step a)).1.1
      have hS := (D.specializationData.pure (subSubUZero s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))).1.1
      have h₂ : (D.specializationData.specialize ((Z.F (s.x i)).step a)).columnImage (fun j => s.v j i) ≤
          D.specializationData.specialize (subSubUZero s.v (fun i => Z.F (s.x i)) s.β (a + s.β i)) := by
        refine (grp_over_bound_low D.specializationData _ _).trans (D.specializationData.specialize.monotone ?_)
        simpa only [add_sub_cancel_right] using step_bound_in_proof_interval_integral_hanti s.v (fun i => Z.F (s.x i)) s.β (a + s.β i) i
      calc columnImage (fun j => s.v j i) (D.R.T.scale (-a) (D.R.mvPolynomialEqLam (s.x i) a))
          = D.R.T.scale (-a) ((D.specializationData.specialize ((Z.F (s.x i)).step a)).columnImage fun j => s.v j i) := by
            rw [scalar_column_image_identity_scalar_column_image_le_s _ _ hb, D.hGrpOverIdentitySubmoduleSystemIdentity _ _ (hs.1 i)]
        _ ≤ D.R.T.scale (-a) (D.specializationData.specialize (subSubUZero s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))) :=
            (ClosedSubmoduleSystem.monotone_in_proof _ (scalar_column_image_membership _ hb) hS).2 h₂
        _ = D.R.T.scale (s.β i) (D.R.T.scale (-(a + s.β i)) _) := by
            rw [← ClosedSubmoduleSystem.single_eq_mul _ _ hS]
            congr 1
            ring
        _ ≤ _ := (ClosedSubmoduleSystem.monotone_in_proof _ (D.R.T.scale_mem_C _ _ hS) hB.1).2 (hupImpl _)
    have h₃ : (D.R.U (s.x i)).columnImage (fun j => s.v j i) ≤ D.R.T.scale (s.β i) B := comap_submodule_iff.2 (h₁.trans inf_le_right)
    rw [← scalar_column_image_identity_scalar_column_image_le_s _ _ hU]
    refine ((ClosedSubmoduleSystem.monotone_in_proof _ (scalar_column_image_membership _ hU) hB').2 h₃).trans_eq ?_
    rw [← ClosedSubmoduleSystem.single_eq_mul _ _ hB.1, neg_add_cancel, ClosedSubmoduleSystem.s_identity hB.1]
  refine ⟨B, hupImpl, ?_⟩
  have hidx := ClosedSubmoduleSystem.comap_distinct_eq_integral_identity hAlgebraMapIdentityLow hn
  rw [ClosedSubmoduleSystem.comapDistinct, D.R.T.rel_eq_zero_of_le hle, ENNReal.toReal_zero, sub_zero, D.R.value s hs, hvol, hrk, ← jd,
    ← rep_deg_gt hs] at hidx
  have hfin := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(D.R.T.fin B hAlgebraMapIdentityLow).1, (D.R.T.fin _ hn).2⟩) (D.R.T.toMeasuredSubmoduleSystem.rel_bound_trans _ _ _)
  rw [← hidx, ENNReal.ofReal_toReal hfin]

end SupCommLeSupOfLeLeftTheory
end ArithmeticProofFramework
