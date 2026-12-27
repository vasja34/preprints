-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.ComapSubmodule
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
universe u
variable {R : Type} [CommRing R] {M : MeasuredSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_antisymm_le_i_inf_eq {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n :=
  le_antisymm (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).le.trans (hg (le_max_right q n))))
    (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).ge.trans (hf (le_max_right q n))))

variable (M) in
def lengthInProof (A B : ℕ → M.toSubmoduleSystem.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toSubmoduleSystem.Sub ι}

theorem value_eq_zero_antitone_lim (h : ∀ q, ∃ q', A q' ≤ B q) : lengthInProof M A B = 0 :=
  le_zero_iff.1 (iSup_le fun q => (h q).elim fun q' hq => iInf_le_of_le q' (M.rel_eq_zero_of_le hq).le)

theorem key_fin_bound_eq {A' B' : ℕ → M.toSubmoduleSystem.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : lengthInProof M A B = lengthInProof M A' B' :=
  iSup_congr fun q => le_antisymm_le_i_inf_eq (fun _ _ h => M.rel_bound_enn_real (hA h) _)
    (fun _ _ h => M.rel_bound_enn_real (hA' h) _) q (h q)

theorem add_bound_antitone_lim (A B C : ℕ → M.toSubmoduleSystem.Sub ι) : lengthInProof M A C ≤ lengthInProof M A B + lengthInProof M B C := by
  refine iSup_le fun q => ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q))
  rw [ENNReal.add_iInf]
  refine le_iInf fun q' => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun q => ⨅ q', M.rel (A q') (B q)) q') le_rfl)
  rw [ENNReal.iInf_add]
  exact le_iInf fun q'' => iInf_le_of_le q'' (M.rel_bound_trans _ _ _)

theorem add_identity_antitone_lim (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : lengthInProof M A C = lengthInProof M A B + lengthInProof M B C := by
  refine le_antisymm (add_bound_antitone_lim A B C) ?_
  refine (ENNReal.iSup_add_iSup_of_monotone (f := fun q => ⨅ q', M.rel (A q') (B q))
    (g := fun q => ⨅ q', M.rel (B q') (C q)) (fun _ _ h => iInf_mono fun _ => M.rel_bound _ (hB h))
    fun _ _ h => iInf_mono fun _ => M.rel_bound _ (hC h)).trans_le ?_
  refine iSup_mono fun q => le_iInf fun n => ?_
  have hq : q ≤ max q n := le_max_left q n
  refine (add_le_add (iInf_le _ (max q n)) (iInf_le _ (max q n))).trans
    (le_trans ?_ (M.rel_bound_enn_real (hA (le_max_right q n)) _))
  rw [← M.rel_identity (A _) (C q),
    M.rel_add (le_inf le_sup_right (hCB q) : C q ≤ (A (max q n) ⊔ C q) ⊓ B q) inf_le_left, M.rel_inf]
  exact add_le_add (M.rel_bound_enn_real le_sup_left _)
    (M.rel_bound_enn_real (le_inf ((hBA _).trans le_sup_left) (hB hq)) _)

variable {P : ℕ → M.toSubmoduleSystem.Sub Unit} (hP : Antitone P)

theorem tow_gt : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem (linearIndependentEqInl hP) fun S T => lengthInProof M (tow hP S) (tow hP T) where
  rel_eq_zero h := value_eq_zero_antitone_lim fun q => ⟨q, tow_bound hP h q⟩
  hRelIdentity S T := key_fin_bound_eq (tow_in_proof hP S).anti (tow_in_proof hP S).anti fun q q' h => by
    rw [tow_identity_lattice_systems_and_degrees]
    exact M.rel_identity_anti (by rw [← inf_assoc, inf_eq_left.2 ((tow_in_proof hP S).anti h)])
  rel_add {_ _ S T U} h h' := add_identity_antitone_lim (tow_in_proof hP S).anti (tow_in_proof hP T).anti (tow_in_proof hP U).anti
    (tow_bound hP h) (tow_bound hP h')
  rel_map t S T := key_fin_bound_eq (tow_in_proof hP _).anti (tow_in_proof hP S).anti fun q q' h => by
    rw [tow_identity_anti, tow_identity_comap_submodule, sup_comm, M.rel_identity_trans ((tow_in_proof hP T).anti h), M.rel_map_comap]

variable (M P) in
structure InlCondition where
  N : CompleteMeasuredSubmoduleSystem.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.toSubmoduleSystem.Sub ι) → N.toSubmoduleSystem.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleSystem.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = lengthInProof M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toSubmoduleSystem.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleSystem.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.toSubmoduleSystem.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleSystem.Sub ι}, SubAntiAntitoneTowData P A → SubAntiAntitoneTowData P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.toSubmoduleSystem.Sub κ}, SubAntiAntitoneTowData P B →
    lim (fun q => (B q).comap t) = (lim B).comap t

open Classical in
def mk' (A : ℕ → M.toSubmoduleSystem.Sub ι) : (linearIndependentEqInl hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem is_localization_eq_aeval (hA : Antitone A) : (mk' hP A).1 = submoduleComapSubmodule P A := by rw [mk', dite_eq_left hA]; rfl

include hP in
theorem exists_integral_model : Nonempty (InlCondition M P) := by
  obtain ⟨N, φ, hφ⟩ := (MeasuredSubmoduleSystem.subringLinearMap _ _ (tow_gt hP)).algebraic_independent_le_card
  refine ⟨{ N := N, lim := fun A => φ.app _ (mk' hP A), rel := ?_, bot := ?_, sup := ?_, map := ?_, inf := ?_,
            comap := ?_ }⟩
  · intro ι _ A B hA hB
    refine (hφ ι _ _).trans (key_fin_bound_eq (tow_in_proof hP _).anti hA fun q q' h => ?_)
    rw [tow_identity hP (is_localization_eq_aeval hP hA).symm, tow_identity hP (is_localization_eq_aeval hP hB).symm, sup_comm,
      M.rel_identity_trans ((span_bound_left (hP h)).trans le_sup_right)]
  · intro ι _
    rw [← φ.app_eq_bot]
    exact congrArg _ (Subtype.ext ((is_localization_eq_aeval hP antitone_const).trans (submodule_eq_bot P)))
  · intro ι _ A B hA hB
    rw [← φ.app_sup]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_sup_subspace, is_localization_eq_aeval hP hA, is_localization_eq_aeval hP hB, ← submodule_identity_comap_submodule_lattice_systems_and_degrees']
    exact is_localization_eq_aeval hP (hA.sup hB)
  · intro ι κ _ _ t A hA
    rw [← φ.app_map]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_map_subspace, is_localization_eq_aeval hP hA, is_localization_eq_aeval hP fun _ _ h => mono_identity t (hA h), submodule_identity_comap_submodule_lattice_systems_and_degrees]
  · intro ι _ A B hA hB
    rw [← φ.app_identity]
    refine congrArg _ (Subtype.ext ?_)
    rw [sub_matrix_eq, is_localization_eq_aeval hP hA.anti, is_localization_eq_aeval hP hB.anti, is_localization_eq_aeval hP (hA.degree_of_le_n hB).anti, submodule_identity_degree_of_le_n hA hB]
  · intro ι κ _ _ t B hB
    rw [← φ.app_comap]
    refine congrArg _ (Subtype.ext ?_)
    rw [comap_submodule_eq_comap, is_localization_eq_aeval hP hB.anti, is_localization_eq_aeval hP (hB.comap_submodule t).anti, submodule_identity_anti t hB]

namespace InlCondition
variable (r : InlCondition M P)

theorem lim_bound (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B := by
  refine r.N.strict ?_
  rw [r.rel hA hB]
  exact le_zero_iff.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendsto_gt_rel_antitone_lim (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  have h₀ : ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι) = 0 := le_zero_iff.1
    ((le_iSup (fun q => ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι)) q).trans
      ((r.rel hA hB).symm.trans (r.N.rel_eq_zero_of_le h)).le)
  exact h₀ ▸ tendsto_atTop_iInf fun _ _ h => M.rel_bound_enn_real (hA h) _

theorem lim_bound_antitone_lim (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (value_eq_zero_antitone_lim h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.lim_bound_antitone_lim hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem lim_identity_tagged_functional_realization (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm
    (r.lim_bound_antitone_lim hA hB fun q => ⟨max n q, (h _ (le_max_left n q)).le.trans
      ((hB (le_max_right n q)).trans le_sup_left)⟩)
    (r.lim_bound_antitone_lim hB hA fun q => ⟨max n q, (h _ (le_max_left n q)).ge.trans
      ((hA (le_max_right n q)).trans le_sup_left)⟩)

include hP in
theorem lim_identity_antitone_lim (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.lim_bound_antitone_lim (sup_le_sup_span_bound_gt hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (sup_le_sup_span_bound_gt hP hA).anti fun _ => le_sup_left)
end InlCondition

end ArithmeticProofFramework.DepCondition
