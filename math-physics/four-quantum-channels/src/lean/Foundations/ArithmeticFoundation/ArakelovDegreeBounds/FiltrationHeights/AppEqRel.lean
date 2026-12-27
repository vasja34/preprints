-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework

namespace RealValuedLattice
variable {L L' L'' : Type*} [Lattice L] [RealValuedLattice L] [Lattice L'] [RealValuedLattice L'] [Lattice L''] [RealValuedLattice L'']

theorem sub_le_sub_le_map_sup_le {f : L → L'} (hf : Monotone f)
    (hvImpl : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rankDistance (f a) (f b) ≤ rankDistance a b :=
  (sub_le_sub (strict_monotone_le (hf.le_map_sup a b)) (strict_monotone_le (hf.map_inf_le a b))).trans (hvImpl _ _ inf_le_sup)

theorem le_antisymm_le_of_forall_pos_le_add_eq {s : Set L} (dense : ∀ a, a ∈ rankClosure s) {f g : L → L'} (hf : ∀ a b, rankDistance (f a) (f b) ≤ rankDistance a b)
    (hg : ∀ a b, rankDistance (g a) (g b) ≤ rankDistance a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine eq_of_rel_add_rel_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (rank_distance_nonneg _ _))
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (half_pos hε)
  have h₁ := rel_triangle (f a) (f b) (g a)
  have h₂ := hg a b
  rw [← h b hb, sup_comm_inf_comm_eq] at h₂
  linarith [hf a b]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b')) (dense : ∀ a, a ∈ rankClosure {b | ∃ b', P b b'})
include val_eq inf

theorem val_eq_inf_eq {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : rankDistance a' b' = rankDistance a b := by
  rw [add_identity_a_eq_top, add_identity_a_eq_top, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem exists_dense_one_div_pos_of_nat (a : L) : ∃ c : L', ∀ x x', P x x' → rankDistance c x' ≤ rankDistance a x := by
  choose b hb is_open_mem_target using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_lim_sig b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [val_eq_inf_eq val_eq inf (hb' m) (hb' n)]
    linarith [rel_triangle (b m) a (b n), sup_comm_inf_comm_eq (b m) a, is_open_mem_target m, is_open_mem_target n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (rankDistance a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  have e := val_eq_inf_eq val_eq inf (hb' n) hx
  linarith [rel_triangle c (b' n) x', sup_comm_inf_comm_eq c (b' n), rel_triangle (b n) a x, sup_comm_inf_comm_eq (b n) a, is_open_mem_target n]

theorem app_eq_rel : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using exists_dense_one_div_pos_of_nat val_eq inf dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq_of_rel_add_rel_eq_zero (le_antisymm ((hf a a a' h).trans_eq (value_eq_zero_directed_partial_sups a)) (rank_distance_nonneg _ _))
  have eval_bound_in_proof : ∀ a b, rankDistance (f a) (f b) ≤ rankDistance a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, is_open_mem_target⟩ := dense b (ε / 2) (half_pos hε)
    linarith [rel_triangle (f a) x' (f b), sup_comm_inf_comm_eq x' (f b), hf a x x' hx, hf b x x' hx, rel_triangle a b x]
  refine ⟨f, ext, fun a => ?_, fun a b => ?_⟩
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, is_open_mem_target⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (sub_bound (f a) x')
    have h₂ := abs_le.1 (sub_bound a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  · refine le_antisymm_le_of_forall_pos_le_add_eq dense (f := fun a => f (a ⊓ b)) (g := fun a => f a ⊓ f b)
      (fun _ _ => (eval_bound_in_proof _ _).trans (rel_identity_add_le_add_le ..)) (fun _ _ => (rel_identity_add_le_add_le ..).trans (eval_bound_in_proof _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [inf_comm a, inf_comm (f a)]
    refine le_antisymm_le_of_forall_pos_le_add_eq dense (f := fun b => f (b ⊓ a)) (g := fun b => f b ⊓ f a)
      (fun _ _ => (eval_bound_in_proof _ _).trans (rel_identity_add_le_add_le ..)) (fun _ _ => (rel_identity_add_le_add_le ..).trans (eval_bound_in_proof _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (inf hb ha), ext _ _ ha, ext _ _ hb]
end Extend
end RealValuedLattice

end ArithmeticProofFramework
