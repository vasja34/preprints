-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem submodule_system_sub_low_sub {J : Type} [Fintype J] (X : J → M.Sub ι) :
    rank (M := M) (SubmoduleSystem.Sub.pi X) = ∑ j, rank (X j) := by
  classical
  have key : ∀ s : Finset J, rank (M := M) (SubmoduleSystem.Sub.pi fun j => if j ∈ s then X j else ⊥) = ∑ j ∈ s, rank (X j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [rank_bot]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, rank_eq_rank_map_add_rank_inf_ker (selImpl R fun i => (i, j))]
      congr 2
      · refine a_eq_b fun y => ?_
        simp only [sel_iff, submodule_system_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [Function.comp_def] using hx j
        · refine fun hy => ⟨fun p => if p.2 = j then y p.1 else 0, fun k => ?_, by funext i; simp⟩
          by_cases hk : k = j
          · simpa [hk] using hy
          · simp only [hk, ite_false]
            exact Submodule.zero_mem _
      · refine a_eq_b fun x => ?_
        simp only [iff_iff, submodule_system_iff, comap_submodule_iff_order_on_submodules, sub_iff_s_identity]
        constructor
        · rintro ⟨hx, h0⟩ k
          by_cases hk : k = j
          · subst hk
            rw [show (fun i => x (i, k)) = 0 from h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
        · intro hx
          have h0 : (fun i => x (i, j)) = 0 := by simpa [hj, sub_iff_s_identity] using hx j
          refine ⟨fun k => ?_, h0⟩
          by_cases hk : k = j
          · subst hk
            rw [h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
  simpa using key Finset.univ

theorem comap_submodule_sel_low_sub (e : κ ≃ ι) (X : M.Sub κ) : rank (M := M) (X.comap (selImpl R e)) = rank X := by
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl R e)]
  have h₁ : (X.comap (selImpl R e)).map (selImpl R e) = X := a_eq_b fun y => by
    simp only [sel_iff, comap_submodule_iff_order_on_submodules]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.comap (selImpl R e) ⊓ SubmoduleSystem.Sub.comap (selImpl R e) ⊥ = ⊥ := bot_unique fun x hx => sub_iff_s_identity.2 <| by
    have : x ∘ e = 0 := sub_iff_s_identity.1 (comap_submodule_iff_order_on_submodules.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, rank_bot, add_zero]

namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := SubmoduleSystem.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := SubmoduleSystem.Sub.pow ι (C.c j.succ)
theorem low_bound_gaussian_models (j : Fin C.n) : C.low ι j ≤ C.up ι j := span_bound_left (C.anti j.castSucc_lt_succ.le)

def oneLeValuation (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem low_bound_low_sub (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.oneLeValuation j S := le_sup_right
theorem sup_le_inf_le_right_le (j : Fin C.n) (S : M.Sub ι) : C.oneLeValuation j S ≤ C.up ι j := sup_le inf_le_right (C.low_bound_gaussian_models j)
theorem cell_bound (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.oneLeValuation j S ≤ C.oneLeValuation j S' :=
  sup_le_sup_right (inf_le_inf_right _ h) _
theorem s_identity_low_sub {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.oneLeValuation j S = S := by
  rw [oneLeValuation, inf_eq_left.2 h', sup_eq_left.2 h]
theorem s_identity_low_bound_eq (j : Fin C.n) (S : M.Sub ι) : C.oneLeValuation j (C.oneLeValuation j S) = C.oneLeValuation j S :=
  C.s_identity_low_sub (C.low_bound_low_sub j S) (C.sup_le_inf_le_right_le j S)
theorem inf_eq_right_sup_eq_left_eq {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.oneLeValuation j S = C.up ι j := by
  rw [oneLeValuation, inf_eq_right.2 h, sup_eq_left.2 (C.low_bound_gaussian_models j)]
theorem low_identity_low_sub {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.oneLeValuation j S = C.low ι j :=
  sup_eq_right.2 (inf_le_left.trans h)
theorem cell_eq_f_iff (j : Fin C.n) (S : M.Sub ι) :
    rank (C.oneLeValuation j S) - rank (C.low ι j) = rank (S ⊓ C.up ι j) - rank (S ⊓ C.low ι j) := by
  have := rank_sup_add_rank_inf (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.low_bound_gaussian_models j)] at this
  rw [oneLeValuation]; linarith

abbrev SupportLeUniv : Type u := (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.castSucc).1
def idealInclusion (ι : Type) : (ι → C.SupportLeUniv) →ₗ[R] (ι → C.grImpl.W) :=
  LinearMap.compLeft ((SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def detEqFromCols (ι : Type) (j : Fin C.n) : (ι → C.SupportLeUniv) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem surjective_comap : Function.Surjective (C.idealInclusion ι) := fun z => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (z i)
  exact ⟨x, funext hx⟩
theorem range_identity_ideal_inclusion_mem (x : ι → C.SupportLeUniv) (j : Fin C.n) : C.detEqFromCols ι j x ∈ (C.up ι j).1 :=
  aeval_mem_submodule_fix_sub.2 fun i => submodule_system_iff.1 (x i).2 j
theorem range_identity (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.detEqFromCols ι j x = y j :=
  ⟨fun i => ⟨fun p => y p.2 i, submodule_system_iff.2 fun j => aeval_mem_submodule_fix_sub.1 (hy j) i⟩, fun _ => rfl⟩
theorem ideal_inclusion_iff_low (x x' : ι → C.SupportLeUniv) :
    C.idealInclusion ι x = C.idealInclusion ι x' ↔ ∀ j, C.detEqFromCols ι j x - C.detEqFromCols ι j x' ∈ (C.low ι j).1 := by
  simp only [funext_iff, aeval_mem_submodule_fix_sub]
  rw [forall_comm]
  refine forall_congr' fun i => (Submodule.Quotient.eq _).trans ?_
  exact submodule_system_iff
omit [Fintype κ] in
theorem ideal_inclusion_eq_arithmetic_action (t : Matrix κ ι R) (x : ι → C.SupportLeUniv) : C.idealInclusion κ (arithmeticAction C.SupportLeUniv t x) = arithmeticAction C.grImpl.W t (C.idealInclusion ι x) := by
  funext k
  simp only [arithmetic_action_eq_sum]
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (Submodule.mkQ _) _ _)
omit [Fintype κ] in
theorem arithmetic_action_identity_low_sub (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.SupportLeUniv) :
    C.detEqFromCols κ j (arithmeticAction C.SupportLeUniv t x) = arithmeticAction M.W t (C.detEqFromCols ι j x) := by
  funext k
  simp [detEqFromCols, arithmetic_action_eq_sum]

def submoduleLowSub (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.grImpl.W) :=
  (⨅ j, (C.oneLeValuation j (S j)).1.comap (C.detEqFromCols ι j)).map (C.idealInclusion ι)
theorem ideal_inclusion_iff_low_sub (S : Fin C.n → M.Sub ι) (x : ι → C.SupportLeUniv) :
    C.idealInclusion ι x ∈ C.submoduleLowSub S ↔ ∀ j, C.detEqFromCols ι j x ∈ (C.oneLeValuation j (S j)).1 := by
  simp only [submoduleLowSub, Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨x', hx', e⟩ j => ?_, fun h => ⟨x, h, rfl⟩⟩
  simpa using Submodule.sub_mem _ (hx' j) (C.low_bound_low_sub j (S j) ((C.ideal_inclusion_iff_low x' x).1 e j))
def comapDistinct (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem submodule_system_identity_low_sub (S : Fin C.n → M.Sub ι) : SubmoduleSystem.submoduleProductSubmodules _ _ (C.submoduleLowSub S) =
    ((SubmoduleSystem.Sub.pi fun j => C.oneLeValuation j (S j)).comap (selImpl R (C.comapDistinct ι))).1 := by
  ext x
  rw [comap_submodule_iff_order_on_submodules, submodule_system_iff]
  constructor
  · rintro ⟨h, hx⟩
    exact (C.ideal_inclusion_iff_low_sub S fun i => ⟨_, h i⟩).1 hx
  · intro hx
    have h : ∀ i, (fun k => x (i, k)) ∈ (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      submodule_system_iff.2 fun j => aeval_mem_submodule_fix_sub.1 (C.sup_le_inf_le_right_le j _ (hx j)) i
    exact ⟨h, (C.ideal_inclusion_iff_low_sub S fun i => ⟨_, h i⟩).2 hx⟩
theorem submodule_membership_low_sub (S : Fin C.n → M.Sub ι) : C.submoduleLowSub S ∈ C.grImpl.D ι := by
  change SubmoduleSystem.submoduleProductSubmodules _ _ (C.submoduleLowSub S) ∈ M.D _
  rw [submodule_system_identity_low_sub]
  exact Subtype.property _
def framePre (S : Fin C.n → M.Sub ι) : C.grImpl.Sub ι := ⟨C.submoduleLowSub S, C.submodule_membership_low_sub S⟩
theorem frame_pre_iff_mul {S : Fin C.n → M.Sub ι} {x : ι → C.SupportLeUniv} :
    C.idealInclusion ι x ∈ (C.framePre S).1 ↔ ∀ j, C.detEqFromCols ι j x ∈ (C.oneLeValuation j (S j)).1 := C.ideal_inclusion_iff_low_sub S x
theorem a_le_b_low_sub {A B : C.grImpl.Sub ι} (h : ∀ x, C.idealInclusion ι x ∈ A.1 → C.idealInclusion ι x ∈ B.1) : A ≤ B := fun z hz => by
  obtain ⟨x, rfl⟩ := C.surjective_comap z
  exact h x hz
theorem g_identity_low_sub {A B : C.grImpl.Sub ι} (h : ∀ x, C.idealInclusion ι x ∈ A.1 ↔ C.idealInclusion ι x ∈ B.1) : A = B :=
  le_antisymm (C.a_le_b_low_sub fun x => (h x).1) (C.a_le_b_low_sub fun x => (h x).2)

theorem frame_pre_bound {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.oneLeValuation j (S j) ≤ C.oneLeValuation j (S' j)) :
    C.framePre S ≤ C.framePre S' := C.a_le_b_low_sub fun _ hx => C.frame_pre_iff_mul.2 fun j => h j (C.frame_pre_iff_mul.1 hx j)
theorem frame_pre_identity_one_le_valuation {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.oneLeValuation j (S j) = C.oneLeValuation j (S' j)) :
    C.framePre S = C.framePre S' := le_antisymm (C.frame_pre_bound fun j => (h j).le) (C.frame_pre_bound fun j => (h j).ge)
theorem frame_pre_identity_step (S : Fin C.n → M.Sub ι) : C.framePre (fun j => C.oneLeValuation j (S j)) = C.framePre S :=
  C.frame_pre_identity_one_le_valuation fun j => C.s_identity_low_bound_eq j _
theorem frame_pre_eq_top {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.framePre S = ⊤ :=
  top_unique (C.a_le_b_low_sub fun x _ => C.frame_pre_iff_mul.2 fun j => C.inf_eq_right_sup_eq_left_eq (h j) ▸ C.range_identity_ideal_inclusion_mem x j)
theorem frame_pre_eq_bot {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.framePre S = ⊥ :=
  bot_unique (C.a_le_b_low_sub fun x hx => sub_iff_s_identity.2 <| by
    rw [← (C.idealInclusion ι).map_zero, ideal_inclusion_iff_low]
    intro j
    simpa [C.low_identity_low_sub (h j)] using C.frame_pre_iff_mul.1 hx j)

theorem frame_pre_identity_low_sub (S : M.Sub ι) : C.subFiniteMassSystems ι S = C.framePre fun _ => S := C.g_identity_low_sub fun x => by
  have h := (C.submodule_system_iff_finite_mass_submodule_system_lax_hom ι).choose_spec.2.2 S fun p => (x p.1).1 p.2
  rw [frame_pre_iff_mul]
  refine Iff.trans ?_ h
  exact ⟨fun hx => ⟨fun i => (x i).2, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem frame_pre_low (S : Fin C.n → M.Sub ι) :
    rank (M := C.grImpl) (C.framePre S) = ∑ j, (rank (C.oneLeValuation j (S j)) - rank (C.low ι j)) := by
  have e : ∀ T : Fin C.n → M.Sub ι, (⟨SubmoduleSystem.submoduleProductSubmodules _ _ (C.framePre T).1, (C.framePre T).2⟩ : M.Sub (ι × Unit × Fin C.n)) =
      (SubmoduleSystem.Sub.pi fun j => C.oneLeValuation j (T j)).comap (selImpl R (C.comapDistinct ι)) := fun T => Subtype.ext (C.submodule_system_identity_low_sub T)
  rw [rank, ← C.frame_pre_eq_bot (S := C.low ι) fun _ => le_rfl]
  change (M.rel ⟨SubmoduleSystem.submoduleProductSubmodules _ _ (C.framePre S).1, (C.framePre S).2⟩
    ⟨SubmoduleSystem.submoduleProductSubmodules _ _ (C.framePre (C.low ι)).1, (C.framePre (C.low ι)).2⟩).toReal = _
  simp only [e, C.low_identity_low_sub le_rfl]
  rw [rel_eq_sub (monotone_setoid _ (sub_bound_order_on_submodules fun j => C.low_bound_low_sub j _)), comap_submodule_sel_low_sub, comap_submodule_sel_low_sub,
    submodule_system_sub_low_sub, submodule_system_sub_low_sub, Finset.sum_sub_distrib]

theorem frame_pre_identity (S S' : Fin C.n → M.Sub ι) :
    C.framePre S ⊓ C.framePre S' = C.framePre fun j => C.oneLeValuation j (S j) ⊓ C.oneLeValuation j (S' j) := C.g_identity_low_sub fun x => by
  have e : ∀ j, C.oneLeValuation j (C.oneLeValuation j (S j) ⊓ C.oneLeValuation j (S' j)) = C.oneLeValuation j (S j) ⊓ C.oneLeValuation j (S' j) := fun j =>
    C.s_identity_low_sub (le_inf (C.low_bound_low_sub _ _) (C.low_bound_low_sub _ _)) (inf_le_left.trans (C.sup_le_inf_le_right_le _ _))
  simp only [iff_iff, frame_pre_iff_mul, e, forall_and]

theorem frame_pre_identity_gaussian_models (S S' : Fin C.n → M.Sub ι) :
    C.framePre S ⊔ C.framePre S' = C.framePre fun j => C.oneLeValuation j (S j) ⊔ C.oneLeValuation j (S' j) := by
  have e : ∀ j, C.oneLeValuation j (C.oneLeValuation j (S j) ⊔ C.oneLeValuation j (S' j)) = C.oneLeValuation j (S j) ⊔ C.oneLeValuation j (S' j) := fun j =>
    C.s_identity_low_sub ((C.low_bound_low_sub _ _).trans le_sup_left) (sup_le (C.sup_le_inf_le_right_le _ _) (C.sup_le_inf_le_right_le _ _))
  refine le_antisymm (sup_le (C.frame_pre_bound fun j => (e j).symm ▸ le_sup_left)
    (C.frame_pre_bound fun j => (e j).symm ▸ le_sup_right)) (C.a_le_b_low_sub fun x hx => ?_)
  simp only [frame_pre_iff_mul, e, add_iff_s_identity] at hx
  choose y hy z hz h using hx
  obtain ⟨y', hy'⟩ := C.range_identity y fun j => C.sup_le_inf_le_right_le j _ (hy j)
  refine add_iff_s_identity.2 ⟨C.idealInclusion ι y', C.frame_pre_iff_mul.2 fun j => hy' j ▸ hy j, C.idealInclusion ι (x - y'), C.frame_pre_iff_mul.2 fun j => ?_,
    by rw [← map_add, add_sub_cancel]⟩
  rw [map_sub, hy', ← h, add_sub_cancel_left]
  exact hz j

theorem frame_pre_identity_matrix (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.framePre S).map t = C.framePre fun j => (S j ⊓ C.up ι j).map t := by
  have e : ∀ j, C.oneLeValuation j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι j).map t ⊔ C.low κ j := fun j => by
    rw [oneLeValuation, inf_eq_left.2 ((mono_identity t inf_le_right).trans (arithmetic_action_sum_mem_le t _))]
  refine le_antisymm (comap_submodule_iff.2 (C.a_le_b_low_sub fun x hx => ?_)) (C.a_le_b_low_sub fun x hx => ?_)
  · rw [submodule_system_iff_arithmetic_action, ← ideal_inclusion_eq_arithmetic_action, frame_pre_iff_mul]
    intro j
    have : (C.oneLeValuation j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [oneLeValuation, SubmoduleSystem.Sub.sub_direct_sum_submodules]
      exact sup_le_sup_left (arithmetic_action_sum_mem_le t _) _
    rw [arithmetic_action_identity_low_sub, e]
    exact this ⟨_, C.frame_pre_iff_mul.1 hx j, rfl⟩
  · simp only [frame_pre_iff_mul, e, add_iff_s_identity, spec_iff_top] at hx
    choose y hy z hz h using hx
    choose w hw hy using hy
    obtain ⟨w', hw'⟩ := C.range_identity w fun j => (hw j).2
    refine ⟨C.idealInclusion ι w', C.frame_pre_iff_mul.2 fun j => hw' j ▸ (le_sup_left : _ ≤ C.oneLeValuation j (S j)) (hw j), ?_⟩
    rw [← ideal_inclusion_eq_arithmetic_action, eq_comm, ideal_inclusion_iff_low]
    intro j
    rw [arithmetic_action_identity_low_sub, hw', hy, ← h, add_sub_cancel_left]
    exact hz j

theorem frame_pre_identity_comap (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.framePre S).comap t = C.framePre fun j => (C.oneLeValuation j (S j)).comap t := C.g_identity_low_sub fun x => by
  rw [submodule_system_iff_arithmetic_action, ← ideal_inclusion_eq_arithmetic_action, frame_pre_iff_mul, frame_pre_iff_mul]
  refine forall_congr' fun j => ?_
  have low : C.low ι j ≤ (C.oneLeValuation j (S j)).comap t := comap_submodule_iff.1 ((arithmetic_action_sum_mem_le t _).trans (C.low_bound_low_sub j _))
  have e : C.oneLeValuation j ((C.oneLeValuation j (S j)).comap t) = (C.oneLeValuation j (S j)).comap t ⊓ C.up ι j :=
    sup_eq_left.2 (le_inf low (C.low_bound_gaussian_models j))
  rw [arithmetic_action_identity_low_sub, e]
  exact ⟨fun h => ⟨h, C.range_identity_ideal_inclusion_mem x j⟩, fun h => h.1⟩

theorem direct_sum_submodules_identity_low_sub (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.oneLeValuation j (S.directSum T) = (C.oneLeValuation j S).directSum (C.oneLeValuation j T) := by
  simp only [oneLeValuation, up, low, direct_sum_submodules_identity_rel_bound, direct_sum_submodules_identity_order_on_submodules, direct_sum_submodules_identity_measured_systems]

def mapLeCellBound : LaxHom M C.grImpl where
  app ι _ := C.subFiniteMassSystems ι
  rank_app ι _ := (C.submodule_system_iff_finite_mass_submodule_system_lax_hom ι).choose_spec.1
  app_top ι _ := (C.submodule_system_iff_finite_mass_submodule_system_lax_hom ι).choose_spec.2.1
  map_le t A := by
    rw [frame_pre_identity_low_sub, frame_pre_identity_low_sub, frame_pre_identity_matrix]
    exact C.frame_pre_bound fun j => C.cell_bound j (mono_identity t inf_le_left)
  le_comap t B := by
    rw [frame_pre_identity_low_sub, frame_pre_identity_low_sub, frame_pre_identity_comap]
    refine C.frame_pre_bound fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (comap_submodule_iff.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((mono_identity t inf_le_left).trans (comap_submodule_le_b t B))
      ((mono_identity t inf_le_right).trans (arithmetic_action_sum_mem_le t _)))
  app_directSum A B := C.g_identity_low_sub fun x => by
    rw [frame_pre_identity_low_sub, frame_pre_identity_low_sub, frame_pre_identity_low_sub, direct_sum_submodules_iff_inl, frame_pre_iff_mul]
    simp only [direct_sum_submodules_identity_low_sub, direct_sum_submodules_iff_inl, forall_and]
    exact and_congr (C.frame_pre_iff_mul (x := fun i => x (.inl i))).symm (C.frame_pre_iff_mul (x := fun i => x (.inr i))).symm

theorem bot_le_low_sub (S : M.Sub ι) : rank (M := C.grImpl) (C.subFiniteMassSystems ι S) = rank S := (C.submodule_system_iff_finite_mass_submodule_system_lax_hom ι).choose_spec.1 S
theorem top_identity_low_sub : C.subFiniteMassSystems ι ⊤ = ⊤ := (C.submodule_system_iff_finite_mass_submodule_system_lax_hom ι).choose_spec.2.1
theorem bot_identity_low_sub : C.subFiniteMassSystems ι ⊥ = ⊥ := by rw [frame_pre_identity_low_sub]; exact C.frame_pre_eq_bot fun _ => bot_le
theorem top_identity_bot_le_eq : C.grImpl.mass = M.mass := by rw [mass, ← top_identity_low_sub, bot_le_low_sub, mass]

end SubAntiAntitoneCastSuccLeSuccData
end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
