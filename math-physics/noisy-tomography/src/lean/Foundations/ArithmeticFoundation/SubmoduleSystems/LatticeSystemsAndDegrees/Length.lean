-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RelIdentity
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub

section CompleteMeasuredSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_eq_card_length : M.rel (⊤ : M.toSubmoduleSystem.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toSubmoduleSystem.Sub Unit) ⊥ := by
  rw [← rel_eq_card_measured_systems, sub_eq_top_left, sub_eq_bot_exacts]

theorem rel_distinct_lattice_systems_and_degrees : M.rel (⊤ : M.toSubmoduleSystem.Sub ι) ⊥ ≠ ∞ := by
  rw [rel_eq_card_length]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem rel_distinct (A B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top rel_distinct_lattice_systems_and_degrees (rel_bound_rel_inf_comm _ le_top bot_le)

theorem rel_distinct_length (A B : ℕ → M.toSubmoduleSystem.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top rel_distinct_lattice_systems_and_degrees (iSup_le fun _ => rel_bound_rel_inf_comm _ le_top bot_le)

abbrev lengthInProof (A : M.toSubmoduleSystem.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem rel_identity_length (A B : M.toSubmoduleSystem.Sub ι) : lengthInProof A = (M.rel A B).toReal + lengthInProof (A ⊓ B) := by
  rw [lengthInProof, M.rel_add bot_le (inf_le_left : A ⊓ B ≤ A), M.rel_inf,
    ENNReal.toReal_add (rel_distinct _ _) (rel_distinct _ _)]

theorem rel_identity_lattice_systems_and_degrees {A B : M.toSubmoduleSystem.Sub ι} (h : B ≤ A) : lengthInProof A = (M.rel A B).toReal + lengthInProof B := by
  rw [rel_identity_length A B, inf_eq_right.2 h]

theorem add_identity_lattice_systems_and_degrees (A B : M.toSubmoduleSystem.Sub ι) : lengthInProof (A ⊔ B) + lengthInProof (A ⊓ B) = lengthInProof A + lengthInProof B := by
  rw [rel_identity_lattice_systems_and_degrees (le_sup_right : B ≤ A ⊔ B), rel_identity, rel_identity_length A B, add_right_comm]

theorem strict_mono_sub_length : StrictMono (lengthInProof : M.toSubmoduleSystem.Sub ι → ℝ) := fun A B h => by
  rw [rel_identity_lattice_systems_and_degrees h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (rel_distinct _ _)

theorem tendsto_bound_length (A : ℕ → M.toSubmoduleSystem.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => lengthInProof (A n)) atTop (𝓝 (lengthInProof B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (rel_distinct_length _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (lengthInProof B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (rel_identity_lattice_systems_and_degrees (M.strict (hB n)))

theorem tendsto_bound_lattice_systems_and_degrees (A : ℕ → M.toSubmoduleSystem.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => lengthInProof (A n)) atTop (𝓝 (lengthInProof B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (rel_distinct_length _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (lengthInProof B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (rel_identity_lattice_systems_and_degrees (M.strict (hB n))).symm

@[reducible] def subTransitionMap : RealValuedLattice (M.toSubmoduleSystem.Sub ι) where
  val := lengthInProof
  val_sup_add_val_inf := add_identity_lattice_systems_and_degrees
  strict := strict_mono_sub_length
  up A h _ := tendsto_bound_length A h
  down A h _ := tendsto_bound_lattice_systems_and_degrees A h

theorem exists_is_lub (s : Set (M.toSubmoduleSystem.Sub ι)) : ∃ B, IsLUB s B :=
  letI := subTransitionMap (M := M) (ι := ι)
  RealValuedLattice.exists_is_lub_directed_partial_sups s

theorem exists_is_glb (s : Set (M.toSubmoduleSystem.Sub ι)) : ∃ B, IsGLB s B :=
  letI := subTransitionMap (M := M) (ι := ι)
  RealValuedLattice.exists_is_glb_directed_partial_sups s

theorem add_identity_length {A K : M.toSubmoduleSystem.Sub ι} {A' : M.toSubmoduleSystem.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    lengthInProof A = lengthInProof A' + lengthInProof (A ⊓ K) := by rw [rel_identity_length A K, ← h]
end CompleteMeasuredSubmoduleSystem

theorem submodule_system_identity_length {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (U : ι → M.Sub Unit) : ⨆ i, (Sub.columnImage (fun k => t k i) (U i)).1 =
      ((Sub.pi U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := scalar_column_image_iff.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, submodule_system_iff.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h : j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [arithmetic_action_eq_sum, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum : arithmeticAction M.W (Matrix.of fun k (p : Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [arithmetic_action_eq_sum, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (scalar_column_image_iff.2 ⟨_, submodule_system_iff.1 hx i, rfl⟩)

section strictLength
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L'] (f : BoundedLatticeHom L L') (hvImpl : ∀ a, val (f a) = val a)
include hvImpl

theorem i_sup_le_order_hom_class_eq {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (RealValuedLattice.a_eq_b_directed_partial_sups (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteRankLattice.sup_strict_bound (fun j : PLift J => a j.down) hε
  rw [iSup_plift_down, ← hvImpl (s.sup _), map_finset_sup] at hs
  rw [hvImpl]
  exact hs.le.trans (add_le_add (RealValuedLattice.strict_monotone_le (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)

theorem le_i_inf_order_hom_class_eq {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine RealValuedLattice.a_eq_b_directed_partial_sups (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteRankLattice.inf_lt_add (fun j : PLift J => a j.down) hε
  rw [iInf_plift_down, ← hvImpl (s.inf _), map_finset_inf] at hs
  rw [hvImpl]
  exact (RealValuedLattice.strict_monotone_le (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end strictLength

end ArithmeticProofFramework.RelAddEdistTheory
