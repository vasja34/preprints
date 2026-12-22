-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.OneLeValuation

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.LeISupIdemTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def iteratedPreimage (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ piSubspace fun _ => z.step m) ⊔ piSubspace fun _ => z.step (m + 1)) ⊓ piSubspace fun _ => z'.step (-m)
def grImpl (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, iteratedPreimage z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toSubmoduleSystem.subalgebraEnd}

theorem monotone_sub : Monotone (grImpl z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem iterated_preimage_bound (m : ℤ) (S : M.Sub ι) : iteratedPreimage z z' m S ≤ grImpl z z' S := le_iSup (fun m => iteratedPreimage z z' m S) m

theorem u_identity (U : M.Sub Unit) : (piSubspace fun _ : Unit => U) = U :=
  Sub.ext fun x => (iff_equiv_identity _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem linear_map_congr_fun_eq_fix_sub {f g k : M.toSubmoduleSystem.subalgebraEnd} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val h) w

theorem add_identity_fix_sub (m : ℤ) (w : M.W) : (oneLeValuation e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace SubalgebraEndTopIntIdemData
variable (c : SubalgebraEndTopIntIdemData z z' R e)
include c

theorem aeval_mem_submodule_fix_sub {m : ℤ} {x : ι → M.W} : x ∈ (piSubspace fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [iff_equiv_identity, ← c.evalDistinct, sub_iff_sub_is_compl (c.idem m), forall_const]

theorem step_iff_add_fix_sub {m : ℤ} {x : ι → M.W} :
    x ∈ (piSubspace fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  rw [← c.aeval_mem_submodule_fix_sub, Int.cast_add, Int.cast_one]

theorem step_iff_add_saturated_families {m : ℤ} {x : ι → M.W} : x ∈ (piSubspace fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [iff_equiv_identity, ← c.top_eq_step, sub_iff_sub_is_compl (c.mul_eq_sub_one_le_valuation _), forall_const]
  exact forall_congr' fun i => sub_eq_self

omit [Fintype ι] in
theorem icc_eq_x_fix_sub (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (oneLeValuation e m).1 (x i)) = x := by
  funext i
  have h := LinearMap.congr_fun (congrArg Subtype.val c.icc_eq_one) (x i)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  rw [Finset.sum_apply]
  exact h

theorem iterated_preimage_eq_step (m : ℤ) (S : M.Sub ι) : iteratedPreimage z z' m S = (S ⊓ piSubspace fun _ => z.step m).subRealValuedLattice (oneLeValuation e m) := by
  refine le_antisymm ?_ (iff_sub_sub_is_compl.2 fun s hs => ⟨add_iff_s_identity.2 ⟨s, hs, fun i => -(e (m + 1)).1 (s i), ?_, ?_⟩, ?_⟩)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := add_iff_s_identity.1 hx
    refine ⟨s, hs, funext fun i => ?_⟩
    have := c.step_iff_add_saturated_families.1 hx' i
    rw [Pi.add_apply, map_add, c.step_iff_add_fix_sub.1 ht i] at this
    change (oneLeValuation e m).1 (s i) = s i + t i
    rw [add_identity_fix_sub, c.aeval_mem_submodule_fix_sub.1 hs.2 i, sub_eq_add_neg, eq_neg_of_add_eq_zero_right this]
  · exact c.step_iff_add_fix_sub.2 fun i => by rw [map_neg, linear_map_congr_fun_eq_fix_sub (c.idem _)]
  · funext i
    rw [Pi.add_apply, add_identity_fix_sub, c.aeval_mem_submodule_fix_sub.1 hs.2 i, sub_eq_add_neg]
  · exact c.step_iff_add_saturated_families.2 fun i => linear_map_congr_fun_eq_fix_sub (c.mul_eq_zero_saturated_families (by omega)) _

theorem iterated_preimage_iff_fix_sub {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (iteratedPreimage z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (oneLeValuation e m).1 (s i)) = x := by
  rw [c.iterated_preimage_eq_step, iff_iff_sub]
  simp only [iff_iff, c.aeval_mem_submodule_fix_sub, and_assoc]

theorem iff_inj_is_local_hom {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (grImpl z z' S).1 ↔ ∀ m, (fun i => (oneLeValuation e m).1 (x i)) ∈ (iteratedPreimage z z' m S).1 := by
  refine ⟨fun hx m => ?_, fun hx => ?_⟩
  · have le : grImpl z z' S ≤ (iteratedPreimage z z' m S).subKillScalar (oneLeValuation e m) := iSup_le fun l y hy => by
      obtain ⟨s, -, -, rfl⟩ := c.iterated_preimage_iff_fix_sub.1 hy
      rw [iff_iff_sub_kill_scalar]
      rcases eq_or_ne m l with rfl | hl
      · simpa only [linear_map_congr_fun_eq_fix_sub (c.mul_identity_one_le_valuation m)] using hy
      · exact Set.mem_of_eq_of_mem (funext fun i => linear_map_congr_fun_eq_fix_sub (c.mul_eq_zero_one_le_valuation hl) _) (Submodule.zero_mem _)
    exact le hx
  · rw [← c.icc_eq_x_fix_sub x]
    exact Submodule.sum_mem _ fun m _ => iterated_preimage_bound m S (hx m)

theorem iterated_preimage_identity_fix_sub (m : ℤ) (S : M.Sub ι) : iteratedPreimage z z' m (grImpl z z' S) = iteratedPreimage z z' m S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, -, rfl⟩ := c.iterated_preimage_iff_fix_sub.1 hx
    exact c.iff_inj_is_local_hom.1 hs m
  · obtain ⟨s, -, -, rfl⟩ := c.iterated_preimage_iff_fix_sub.1 hx
    exact c.iterated_preimage_iff_fix_sub.2 ⟨_, iterated_preimage_bound m S hx, fun i => linear_map_congr_fun_eq_fix_sub (c.mul_identity_omega le_rfl) _,
      funext fun i => linear_map_congr_fun_eq_fix_sub (c.mul_identity_one_le_valuation m) _⟩

theorem iterated_preimage_eq_add (m : ℤ) (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => z.step m) =
    FiniteMassSubmoduleSystem.rank (iteratedPreimage z z' m S) + FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => z.step (m + 1 : ℤ)) := by
  rw [FiniteMassSubmoduleSystem.sub_identity_finite_mass_submodule_system_sub (oneLeValuation e m), c.iterated_preimage_eq_step]
  congr 2
  refine Sub.ext fun x => ?_
  simp only [iff_iff, iff_iff_sub_kill_scalar, sub_iff_s_identity, c.aeval_mem_submodule_fix_sub, funext_iff, Pi.zero_apply, add_identity_fix_sub, sub_eq_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun hx i => (hx.2 i).symm.trans (hx.1 i), fun hx => ?_⟩
  have fix : ∀ i, (e m).1 (x i) = x i := fun i => by rw [← hx i, linear_map_congr_fun_eq_fix_sub (c.mul_identity_saturated_families (by omega))]
  exact ⟨fix, fun i => (fix i).trans (hx i).symm⟩

theorem step_int (m : ℤ) (S : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := M) (grImpl z z' S ⊓ piSubspace fun _ => z.step m) = FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => z.step m) := by
  have high : ∀ l : ℤ, R < l →
      FiniteMassSubmoduleSystem.rank (M := M) (grImpl z z' S ⊓ piSubspace fun _ => z.step l) = FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ piSubspace fun _ => z.step l) :=
    fun l hl => by rw [step_eq_bot_one_le_valuation c.int hl, sub_eq_bot_integral_finset_sum_measure_bot_unique, inf_bot_eq, inf_bot_eq]
  rcases le_or_gt m (R + 1) with hm | hm
  · induction m, hm using Int.leInductionDown with
    | base => exact high _ (by omega)
    | pred m _ ih => rw [c.iterated_preimage_eq_add, c.iterated_preimage_eq_add (m - 1) S, c.iterated_preimage_identity_fix_sub, sub_add_cancel, ih]
  · exact high m (by omega)

theorem int_le_rfl_eq (S : M.Sub ι) : FiniteMassSubmoduleSystem.rank (grImpl z z' S) = FiniteMassSubmoduleSystem.rank S := by
  have := c.step_int (-R) S
  rwa [step_eq_top_one_le_valuation c.int le_rfl, sub_eq_top, inf_top_eq, inf_top_eq] at this

theorem top_eq_finrank_identity : grImpl z z' (⊤ : M.Sub ι) = ⊤ := FiniteMassSubmoduleSystem.eq_of_le_of_rank_ge le_top (c.int_le_rfl_eq ⊤).ge

theorem sub_eq_bot_lipschitz_with : grImpl z z' (⊥ : M.Sub ι) = ⊥ := (FiniteMassSubmoduleSystem.eq_of_le_of_rank_ge bot_le (c.int_le_rfl_eq ⊥).le).symm

theorem fix_le (t : Matrix κ ι K) (A : M.Sub ι) : (grImpl z z' A).map t ≤ grImpl z z' (A.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine c.iff_inj_is_local_hom.2 fun m => ?_
  obtain ⟨s, hs, fix, eq⟩ := c.iterated_preimage_iff_fix_sub.1 (c.iff_inj_is_local_hom.1 hx m)
  refine c.iterated_preimage_iff_fix_sub.2 ⟨_, ⟨s, hs, rfl⟩, fun k => ?_, ?_⟩
  · rw [← congrFun (arithmetic_action_identity_derivation_intermediate_field_condition (e m).1 t s) k, funext fix]
  · rw [← arithmetic_action_identity_derivation_intermediate_field_condition, ← arithmetic_action_identity_derivation_intermediate_field_condition, eq]

theorem comap_submodule_bound_fix_sub (t : Matrix κ ι K) (B : M.Sub κ) : grImpl z z' (B.comap t) ≤ (grImpl z z' B).comap t :=
  comap_submodule_iff.1 ((c.fix_le t _).trans (monotone_sub (comap_submodule_iff.2 le_rfl)))

theorem direct_sum_submodules_identity_sub_order_iso (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    iteratedPreimage z z' m (A.directSum B) = (iteratedPreimage z z' m A).directSum (iteratedPreimage z z' m B) := by
  refine Sub.ext fun x => ?_
  simp only [direct_sum_submodules_iff_inl, c.iterated_preimage_iff_fix_sub]
  constructor
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨_, hs.1, fun i => fix _, rfl⟩, _, hs.2, fun i => fix _, rfl⟩
  · rintro ⟨⟨s, hs, fix, eq⟩, t, ht, fix', eq'⟩
    refine ⟨Sum.elim s t, ⟨hs, ht⟩, Sum.rec fix fix', funext (Sum.rec (congrFun eq) (congrFun eq'))⟩

theorem direct_sum_submodules_identity_fix_sub (A : M.Sub ι) (B : M.Sub κ) : grImpl z z' (A.directSum B) = (grImpl z z' A).directSum (grImpl z z' B) :=
  Sub.ext fun x => by simp only [direct_sum_submodules_iff_inl, c.iff_inj_is_local_hom, c.direct_sum_submodules_identity_sub_order_iso, forall_and]

theorem iff_sub_fix_sub (S : M.Sub Unit) : L2Filtration.PairingsCancelAt z z' (grImpl z z' S) :=
  (c.s_eq_step_shift_is_compl _).2 fun m => iff_sub_sub_is_compl.2 fun _ hx => iterated_preimage_bound m S (c.iff_inj_is_local_hom.1 hx m)

theorem s_identity_fix_sub {S : M.Sub Unit} (h : L2Filtration.PairingsCancelAt z z' S) : grImpl z z' S = S := by
  refine FiniteMassSubmoduleSystem.eq_of_le_of_rank_ge (iSup_le fun m => ?_) (c.int_le_rfl_eq S).ge
  rw [c.iterated_preimage_eq_step]
  exact (monotone_l_le _ inf_le_left).trans ((c.s_eq_step_shift_is_compl S).1 h m)

theorem step_u_identity (S : M.Sub Unit) (b : ℝ) :
    FiniteMassSubmoduleSystem.rank (M := M) (grImpl z z' S ⊓ z.step b) = FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ z.step b) := by
  simpa only [u_identity, ← c.int.1 b] using c.step_int ⌈b⌉ S
end SubalgebraEndTopIntIdemData

end BinaryForms.LeISupIdemTheory
end ArithmeticProofFramework
