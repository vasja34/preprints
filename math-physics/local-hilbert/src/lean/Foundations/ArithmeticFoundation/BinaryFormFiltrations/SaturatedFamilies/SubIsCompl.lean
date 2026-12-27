-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub
theorem iff_sub_sub_is_compl {f : M.subalgebraEnd} {A B : M.Sub ι} :
    A.subRealValuedLattice f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

theorem l_sup_eq (f : M.subalgebraEnd) (A B : M.Sub ι) : (A ⊔ B).subRealValuedLattice f = A.subRealValuedLattice f ⊔ B.subRealValuedLattice f :=
  (galois_connection_sub f).l_sup

theorem sub_eq_bot_sub_is_compl (f : M.subalgebraEnd) : (⊥ : M.Sub ι).subRealValuedLattice f = ⊥ := (galois_connection_sub f).l_bot

theorem smul_mem_le (c : R) (f : M.subalgebraEnd) (A : M.Sub ι) : A.subRealValuedLattice (c • f) ≤ A.subRealValuedLattice f :=
  iff_sub_sub_is_compl.2 fun x hx => (A.subRealValuedLattice f).1.smul_mem c ⟨x, hx, rfl⟩

theorem neg_mem_le_antisymm_eq (f : M.subalgebraEnd) (A : M.Sub ι) : A.subRealValuedLattice (-f) = A.subRealValuedLattice f := by
  have le : ∀ g : M.subalgebraEnd, A.subRealValuedLattice (-g) ≤ A.subRealValuedLattice g := fun g => by simpa using smul_mem_le (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))

theorem s_bound_sub_is_compl (f g : M.subalgebraEnd) (A : M.Sub ι) : A.subRealValuedLattice (f - g) ≤ A.subRealValuedLattice f ⊔ A.subRealValuedLattice g := by
  rw [sub_eq_add_neg, ← neg_mem_le_antisymm_eq g]
  exact add_bound_kill_scalar f (-g) A

theorem sum_le_b {J : Type*} {s : Finset J} {f : J → M.subalgebraEnd} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.subRealValuedLattice (f j) ≤ B) : A.subRealValuedLattice (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.subRealValuedLattice g ≤ B) (fun g g' hg hg' => (add_bound_kill_scalar g g' A).trans (sup_le hg hg'))
    ((bot_identity A).trans_le bot_le) h

theorem sub_bound_exists_lim_sig (f g : M.subalgebraEnd) : (⊤ : M.Sub ι).subRealValuedLattice (f * g) ≤ (⊤ : M.Sub ι).subRealValuedLattice f := by
  rw [mul_identity_kill_scalar]
  exact monotone_l_le f le_top

theorem sub_iff_exists_lim_sig {f : M.subalgebraEnd} : (⊤ : M.Sub Unit).subRealValuedLattice f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ bot_identity ⊤⟩
  exact congrFun (sub_iff_s_identity.1 (iff_sub_sub_is_compl.1 h.le (fun _ => w) trivial)) ()

theorem a_identity_sub_is_compl (u : M.subalgebraEndˣ) (A : M.Sub ι) : (A.subRealValuedLattice u.1).subRealValuedLattice u⁻¹.1 = A := by
  rw [← mul_identity_kill_scalar, Units.inv_mul, a_identity_kill_scalar]

theorem a_identity_saturated_families (u : M.subalgebraEndˣ) (A : M.Sub ι) : (A.subRealValuedLattice u⁻¹.1).subRealValuedLattice u.1 = A := by
  rw [← mul_identity_kill_scalar, Units.mul_inv, a_identity_kill_scalar]

theorem sub_iff_sub_is_compl {e : M.subalgebraEnd} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).subRealValuedLattice e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem sub_iff_mul {e f : M.subalgebraEnd} (he : e * e = e) :
    (⊤ : M.Sub Unit).subRealValuedLattice f ≤ (⊤ : M.Sub Unit).subRealValuedLattice e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ sub_bound_exists_lim_sig e f⟩
  exact (sub_iff_sub_is_compl he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()

theorem sub_identity_saturated_families {e e' : M.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e') (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).subRealValuedLattice e ⊓ (⊤ : M.Sub ι).subRealValuedLattice e' = (⊤ : M.Sub ι).subRealValuedLattice (e * e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (sub_bound_exists_lim_sig e e') (h ▸ sub_bound_exists_lim_sig e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(sub_iff_sub_is_compl heImpl).1 hx.2, (sub_iff_sub_is_compl he).1 hx.1]

theorem is_compl_sub {e : M.subalgebraEnd} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).subRealValuedLattice e) ((⊤ : M.Sub ι).subRealValuedLattice (1 - e)) := by
  have heImpl : IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [sub_identity_saturated_families he heImpl.one_sub (by noncomm_ring), heImpl.mul_one_sub_self, bot_identity]
  · simpa only [add_sub_cancel, a_identity_kill_scalar] using add_bound_kill_scalar e (1 - e) (⊤ : M.Sub ι)

end Sub
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
open SubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem value_nonneg_exists_lim_sig (f : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) : rank (M := M) (S.subRealValuedLattice f) ≤ rank S := by
  linarith [sub_identity_finite_mass_submodule_system_sub f S, subspace_rank_nonneg (M := M) (S ⊓ Sub.subKillScalar f ⊥)]

theorem inf_le_inf_right_sub (f : M.toSubmoduleSystem.subalgebraEnd) {S T : M.Sub ι} (h : T ≤ S) :
    rank (M := M) (S.subRealValuedLattice f) - rank (M := M) (T.subRealValuedLattice f) ≤ rank S - rank T := by
  linarith [sub_identity_finite_mass_submodule_system_sub f S, sub_identity_finite_mass_submodule_system_sub f T, pow_le_pow_left_succ_le_succ_le (M := M) (inf_le_inf_right (Sub.subKillScalar f ⊥) h)]

theorem sub_identity_sub_is_compl {J : Sort*} (f : M.toSubmoduleSystem.subalgebraEnd) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).subRealValuedLattice f = ⨆ j, (A j).subRealValuedLattice f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.galois_connection_sub f)

theorem add_bound_exists_lim_sig (A B : M.Sub ι) : rank (A ⊔ B) ≤ rank A + rank B := by
  linarith [rank_sup_add_rank_inf A B, subspace_rank_nonneg (A ⊓ B)]

theorem add_identity_sub_is_compl {A B : M.Sub Unit} (h : IsCompl A B) : rank A + rank B = M.mass := by
  rw [← rank_sup_add_rank_inf, h.sup_eq_top, h.inf_eq_bot, rank_bot, add_zero, mass]

theorem a_le_b_sub_is_compl {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => rank (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  refine sup_eq_right.1 (eq_of_le_of_rank_ge le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (rank B)) (h.mono fun n hn => ?_)
  exact (pow_le_pow_left_succ_le_succ_le (sup_le hn le_sup_left)).trans (add_bound_exists_lim_sig B (T n))
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
