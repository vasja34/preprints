-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.ExistsLimSig
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FiltrationIsometry
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem RadialMetricAction

variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem card_identity_gen_x_identity (x y : M.F) : L2Filtration.jointRankMeasure (subFiniteMassSubmoduleSystemSub ι x) (subFiniteMassSubmoduleSystemSub ι y) = (Fintype.card ι : ℝ≥0) • L2Filtration.jointRankMeasure x y :=
  L2Filtration.measure_identity _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, L2Filtration.joint_rank_measure_ici_prod_ici, step_identity_finite_mass_submodule_system_sub, step_identity_finite_mass_submodule_system_sub, ← sub_submodule_eq, sub_card_eq, sub_card_eq, sub_eq_card_finite_mass_submodule_system_sub,
      NNReal.coe_natCast]

theorem card_identity_finite_mass_systems (x : M.F) : (subFiniteMassSubmoduleSystemSub ι x).rankMeasure = (Fintype.card ι : ℝ≥0) • x.rankMeasure := by
  rw [L2Filtration.rankMeasure, card_identity_gen_x_identity, Measure.map_smul _ (by fun_prop), L2Filtration.rankMeasure]

theorem law_card_identity_eq (x y : M.F) : subFiniteMassSubmoduleSystemSub ι (x ⊞₂ y) = subFiniteMassSubmoduleSystemSub ι x ⊞₂ subFiniteMassSubmoduleSystemSub ι y := by
  have law : (subFiniteMassSubmoduleSystemSub ι (x ⊞₂ y)).rankMeasure = (subFiniteMassSubmoduleSystemSub ι x ⊞₂ subFiniteMassSubmoduleSystemSub ι y).rankMeasure := by
    rw [card_identity_finite_mass_systems, L2Filtration.measure_identity_is_closed_membership, L2Filtration.measure_identity_is_closed_membership, card_identity_gen_x_identity, Measure.map_smul _ (by fun_prop)]
  ext1
  funext c
  refine (RealValuedLattice.a_eq_b_directed_partial_sups ?_ (by rw [← L2Filtration.rank_measure_ici_eq_val_step, ← L2Filtration.rank_measure_ici_eq_val_step, law])).symm
  refine L2Filtration.step_bound_in_proof_add_identity (fun a b => ?_) c
  rw [step_identity_finite_mass_submodule_system_sub, step_identity_finite_mass_submodule_system_sub, step_identity_finite_mass_submodule_system_sub, ← sub_submodule_eq]
  exact span_bound_left (L2Filtration.step_bound_in_proof_sq_eq_sq_value_nonneg_le x y a b)

theorem value_eq_zero_gen_x_identity : subFiniteMassSubmoduleSystemSub ι (0 : M.F) = 0 := by
  ext1
  funext a
  rw [step_identity_finite_mass_submodule_system_sub, L2Filtration.step_eq_bot, L2Filtration.step_eq_bot]
  split_ifs
  exacts [sub_eq_top_left, sub_eq_bot_exacts]

theorem atom_in_proof {x x' : M.F} (h : L2Filtration.IsOpposite x x') : L2Filtration.IsOpposite (subFiniteMassSubmoduleSystemSub ι x) (subFiniteMassSubmoduleSystemSub ι x') := by
  rw [L2Filtration.IsOpposite, ← law_card_identity_eq, h, value_eq_zero_gen_x_identity]

theorem x_identity_gen_x_identity (x : M.F) : subFiniteMassSubmoduleSystemSub Unit x = x := L2Filtration.ext (funext fun a => n_identity (x.step a))

theorem sub_iff_gen_x_identity {x x' : M.F} (h : L2Filtration.IsOpposite x x') : ∃ E : Set M.toSubmoduleSystem.subalgebraEnd,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub ι x) (subFiniteMassSubmoduleSystemSub ι x') S ↔ ∀ e ∈ E, S.subRealValuedLattice e ≤ S := by
  choose e he h₁ h₂ using fun a (ha : x.rankMeasure {a} = 0) => mul_eq_sub (h.is_compl_linear_map ha)
  have cut : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι) a ha,
      S.subRealValuedLattice (e a ha) ≤ S ↔ S = S ⊓ (subFiniteMassSubmoduleSystemSub ι x).step a ⊔ S ⊓ (subFiniteMassSubmoduleSystemSub ι x').step (-a) := fun ι _ S a ha => by
    rw [sub_iff_kill_scalar (he a ha), sub_identity_exists_lim_sig, sub_identity_exists_lim_sig (1 - e a ha), h₁, h₂, step_identity_finite_mass_submodule_system_sub, step_identity_finite_mass_submodule_system_sub]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((atom_in_proof h).s_eq_step_shift_is_compl S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [card_identity_finite_mass_systems, Measure.smul_apply, ha, _root_.smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [card_identity_finite_mass_systems, Measure.smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)

theorem sub_iff_sub {x x' : M.F} (h : L2Filtration.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub ι x) (subFiniteMassSubmoduleSystemSub ι x') S) : L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub κ x) (subFiniteMassSubmoduleSystemSub κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := sub_iff_gen_x_identity h
  refine (hE κ _).2 fun e he => ?_
  rw [subtype_submodule_eq]
  exact Sub.mono_identity t ((hE ι S).1 hS e he)

theorem comap_submodule_gen_x_identity {x x' : M.F} (h : L2Filtration.IsOpposite x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub κ x) (subFiniteMassSubmoduleSystemSub κ x') S) : L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub ι x) (subFiniteMassSubmoduleSystemSub ι x') (S.comap t) := by
  obtain ⟨E, hE⟩ := sub_iff_gen_x_identity h
  refine (hE ι _).2 fun e he => ?_
  rw [← comap_submodule_iff, ← subtype_submodule_eq]
  exact (monotone_l_le e (comap_submodule_le_b t S)).trans ((hE κ S).1 hS e he)

theorem gen_x_identity {x x' : M.F} (h : L2Filtration.IsOpposite x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, L2Filtration.PairingsCancelAt x x' U)
    {S : M.Sub ι} (hS : GeneratedBy 𝒰 ι S) : L2Filtration.PairingsCancelAt (subFiniteMassSubmoduleSystemSub ι x) (subFiniteMassSubmoduleSystemSub ι x') S := by
  induction hS with
  | gen hU => rw [x_identity_gen_x_identity, x_identity_gen_x_identity]; exact h𝒰 _ hU
  | bot => exact (atom_in_proof h).sup_closed_inclusion.1
  | inf _ _ a b => exact (atom_in_proof h).sup_closed_inclusion.2.2.2.1 a b
  | sup _ _ a b => exact (atom_in_proof h).sup_closed_inclusion.2.2.1 a b
  | map t _ a => exact sub_iff_sub h t a
  | comap t _ a => exact comap_submodule_gen_x_identity h t a

end ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
