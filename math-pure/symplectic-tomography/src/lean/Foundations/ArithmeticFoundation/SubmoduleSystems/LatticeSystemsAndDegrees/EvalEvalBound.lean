-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.FromRowsFromCols
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SubCarrier
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace InfAssocFromRowsTheory
open SubmoduleSystem SubmoduleSystem.Sub Matrix ClosedSubmoduleSystem

variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.IsPure (V a))
include pure

theorem submodule_system_membership {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (isUnitGtElim v fun i => V (a i)) ∈ T.C ρ ∧ (isUnitGtElim v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨submodule_system_membership_range_gt_rel v fun _ => (pure _).1, sup_le_le v fun _ => (pure _).2.1.trans (SubmoduleSystem.Sub.n_identity _).le⟩

omit pure in
theorem eval_eq_aeval_eval_eval_bound (d : PosSubmoduleEquivTendstoLocallyData A ι) : d.eval V = ((isUnitGtElim d.v fun i => V (d.a i)) ⊓ comap d.k ⊥).map d.p := by
  rw [PosSubmoduleEquivTendstoLocallyData.eval, t_identity_from_rows_from_cols, t_identity_from_rows_from_cols, t_identity_from_rows_from_cols]

theorem eval_bound_in_proof_eval_eval_bound (d : PosSubmoduleEquivTendstoLocallyData A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  have h := submodule_system_membership pure d.v d.a
  rw [eval_eq_aeval_eval_eval_bound]
  exact ⟨T.map_mem_C _ _ (T.inf_comap_mem_C _ _ h.1 _ (T.bot_mem' _)), mono_identity_le _ (inf_le_left.trans h.2)⟩

theorem inr_bound_identity_eval_eval_bound (d : PosSubmoduleEquivTendstoLocallyData A ι) : T.localRank (T.pureHull (d.eval V)) =
    T.localRank (T.pureHull (isUnitGtElim (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.localRank (T.pureHull (isUnitGtElim (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hX, ho⟩ := submodule_system_membership pure d.v d.a
  have h₁ := inr_bound_identity_direct_sum_submodules d.k hX ho
  have h₂ := inr_bound_identity_direct_sum_submodules (fromRows d.k d.p) hX ho
  have h₃ := inr_bound_identity_direct_sum_submodules d.p (T.inf_comap_mem_C d.k _ hX _ (T.bot_mem' _)) (inf_le_left.trans ho)
  rw [inf_assoc, ← ker_from_rows] at h₃
  rw [← algebra_map_mem_submodule_general_position, ← algebra_map_mem_submodule_general_position, eval_eq_aeval_eval_eval_bound]
  linarith

def evalEvalBound (d : PosSubmoduleEquivTendstoLocallyData A ι) : SubCarrier T ι := subCarrierLatticeSystemsAndDegrees (d.eval V) (eval_bound_in_proof_eval_eval_bound pure d).1 (eval_bound_in_proof_eval_eval_bound pure d).2

theorem pure_identity_eval_eval_bound (a : A) : (evalEvalBound pure (PosSubmoduleEquivTendstoLocallyData.gen a)).1 = V a := by
  change T.pureHull _ = _
  rw [PosSubmoduleEquivTendstoLocallyData.gen_identity_from_rows_from_cols, inr_bound_eq_s (pure a)]

theorem pure_identity (d d' : PosSubmoduleEquivTendstoLocallyData A ι) : evalEvalBound pure (d.degreeOfLeN d') = evalEvalBound pure d ⊓ evalEvalBound pure d' := by
  refine Subtype.ext ?_
  change T.pureHull _ = T.pureHull _ ⊓ T.pureHull _
  rw [PosSubmoduleEquivTendstoLocallyData.eval_identity_pos_submodule_equiv_tendsto_locally_data, inr_bound_identity_pos_submodule_equiv_tendsto_locally_data (eval_bound_in_proof_eval_eval_bound pure d).1 (eval_bound_in_proof_eval_eval_bound pure d).2 (eval_bound_in_proof_eval_eval_bound pure d').1 (eval_bound_in_proof_eval_eval_bound pure d').2]

theorem pure_identity_lattice_systems_and_degrees (t : Matrix κ ι ℤ) (d : PosSubmoduleEquivTendstoLocallyData A ι) : evalEvalBound pure (d.map t) = subCarrier t (evalEvalBound pure d) := by
  refine Subtype.ext ?_
  change T.pureHull _ = T.pureHull (Sub.map t (T.pureHull _))
  rw [PosSubmoduleEquivTendstoLocallyData.eval_identity_from_rows_from_cols, t_identity_from_rows_from_cols, inr_bound_identity_pure t (eval_bound_in_proof_eval_eval_bound pure d).1 (eval_bound_in_proof_eval_eval_bound pure d).2]
end

theorem rank_distance_map_le (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    RealValuedLattice.rankDistance (S.map t : M.Sub κ) (S'.map t) ≤ RealValuedLattice.rankDistance S S' :=
  (le_add_of_nonneg_right (RealValuedLattice.rank_distance_nonneg _ _)).trans (FiniteMassSubmoduleSystem.sub_bound_filtration_heights t S S')

theorem sub_identity_eval_eval_bound (gen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.IsPure (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.localRank (T.pureHull (isUnitGtElim v fun i => V (a i))) = FiniteMassSubmoduleSystem.rank (columnSpan v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → SubCarrier T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.localRank (f ι S).1 = FiniteMassSubmoduleSystem.rank S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (intMatrixCast ℚ t)) = subCarrier t (f ι S) := by
  let P : ∀ (ι : Type) [Fintype ι], M.Sub ι → SubCarrier T ι → Prop := fun ι _ S X =>
    ∃ d : PosSubmoduleEquivTendstoLocallyData A ι, d.eval U = S ∧ evalEvalBound pure d = X
  have val_eq : ∀ (ι : Type) [Fintype ι] {S X}, P ι S X → val X = val S := by
    rintro ι _ _ _ ⟨d, rfl, rfl⟩
    change T.localRank (T.pureHull (d.eval V)) = FiniteMassSubmoduleSystem.rank (M := M) (d.eval U)
    rw [inr_bound_identity_eval_eval_bound pure, PosSubmoduleEquivTendstoLocallyData.exists_matrix_sub, rk, rk, submodule_system_identity_gaussian_real_sub, submodule_system_identity_gaussian_real_sub]
  have inf : ∀ (ι : Type) [Fintype ι] {S X S' X'}, P ι S X → P ι S' X' → P ι (S ⊓ S') (X ⊓ X') := by
    rintro ι _ _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
    exact ⟨d.degreeOfLeN d', PosSubmoduleEquivTendstoLocallyData.eval_identity_pos_submodule_equiv_tendsto_locally_data U d d', pure_identity pure d d'⟩
  have dense : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), S ∈ RealValuedLattice.rankClosure {B | ∃ X, P ι B X} := fun ι _ S ε hε => by
    obtain ⟨B, hB, is_open_mem_target⟩ := (Set.eq_univ_iff_forall.1 (gen ι) S) ε hε
    obtain ⟨d, rfl⟩ := PosSubmoduleEquivTendstoLocallyData.eval_eq_x top hB
    exact ⟨_, ⟨_, d, rfl, rfl⟩, is_open_mem_target⟩
  choose f ext toPIdentitySubringEq valEqInf using fun (ι : Type) [Fintype ι] => RealValuedLattice.app_eq_rel (val_eq ι) (inf ι) (dense ι)
  have eval_bound_in_proof : ∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), RealValuedLattice.rankDistance (f ι S) (f ι S') ≤ RealValuedLattice.rankDistance S S' := fun ι _ =>
    RealValuedLattice.rank_distance_map_le (Monotone.of_map_inf (valEqInf ι)) (toPIdentitySubringEq ι)
  refine ⟨f, fun a => ?_, toPIdentitySubringEq, valEqInf, fun ι κ _ _ t => ?_⟩
  · rw [ext Unit _ _ ⟨PosSubmoduleEquivTendstoLocallyData.gen a, PosSubmoduleEquivTendstoLocallyData.gen_identity_from_rows_from_cols U a, rfl⟩, pure_identity_eval_eval_bound]
  · refine RealValuedLattice.le_antisymm_le_of_forall_pos_le_add_eq (dense ι) (fun _ _ => (eval_bound_in_proof κ _ _).trans (rank_distance_map_le ..))
      (fun _ _ => (sub_carrier_bound ..).trans (eval_bound_in_proof ι _ _)) ?_
    rintro _ ⟨_, d, rfl, rfl⟩
    rw [ext ι _ _ ⟨d, rfl, rfl⟩, ext κ _ _ ⟨d.map t, PosSubmoduleEquivTendstoLocallyData.eval_identity_from_rows_from_cols U t d, rfl⟩, pure_identity_lattice_systems_and_degrees]

end InfAssocFromRowsTheory
end ArithmeticProofFramework
