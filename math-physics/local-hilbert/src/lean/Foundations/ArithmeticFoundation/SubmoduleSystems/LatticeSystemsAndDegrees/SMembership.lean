-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.ShiftUnderScaling

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.StrictSupLeSupRightTheory
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem x_le_y_s_membership (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (hX : ∀ n, X ≤ A n)
    (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| le_zero_iff.1 <| ge_of_tendsto' h fun n =>
    (T.toMeasuredSubmoduleSystem.rel_bound_enn_real (hX n) Y).trans (T.toMeasuredSubmoduleSystem.rel_bound _ (hY n))

theorem tendsto_gt_rel_s_membership (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.toMeasuredSubmoduleSystem.rel_le_enn_real _ _ _

theorem tendsto_bound_s_membership (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, add_zero] using hB), fun n => T.strict (h₀ n), hB⟩

theorem tendsto_bound_mono (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, zero_add] using hB), fun n => T.strict (h₀ n), hB⟩

theorem rel_distinct_shift_add_bot_mem (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.subInProof φ S) (T.scale φ (T.o.pow ι)) ≠ ∞ :=
  LatticeSystem.rel_distinct (N := T.toLatticeSystem) ⟨_, h_s_mem φ hS⟩ ⟨_, h_s_mem_shift_under_scaling φ⟩

theorem add_identity_s_membership (n : ℕ) (S : T.Sub ι) : T.subInProof (n + 1 : ℕ) S ⊔ T.scale n (T.o.pow ι) = T.subInProof n S :=
  sup_assoc_sup_eq_right_eq_isometric_direct_sums (Nat.cast_le.2 n.le_succ) S

theorem tendsto_bound_anti (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.subInProof n S ≤ T.subInProof n (A k)) ∧ Tendsto (fun k => T.rel (T.subInProof n (A k)) (T.subInProof n S)) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => tendsto_bound_s_membership (A := fun k => T.subInProof n (A k))
    (fun k => h_s_mem n (hA k)) (fun k k' h => sup_le_sup_right_le n (anti h)) (rel_distinct_shift_add_bot_mem n (hA 0))
    fun k => T.toMeasuredSubmoduleSystem.rel_bound _ (le_sup_right_le_shift_under_scaling n _)
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (x_le_y_s_membership (tendsto_gt_rel_s_membership (lim (n + 1)) _) (fun k => (le n k).trans (add_identity_s_membership n _).ge) fun _ => le_rfl)
    (x_le_y_s_membership (lim n) (fun k => (sup_le_sup_right (le (n + 1) k) _).trans (add_identity_s_membership n _).le)
      fun _ => le_rfl)
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.subInProof n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem tendsto_bound_monotone (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι) (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.subInProof n (A k) ≤ T.subInProof n S) ∧ Tendsto (fun k => T.rel (T.subInProof n S) (T.subInProof n (A k))) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => tendsto_bound_mono (A := fun k => T.subInProof n (A k))
    (fun k => h_s_mem n (hA k)) (fun k k' h => sup_le_sup_right_le n (mono h)) (rel_distinct_shift_add_bot_mem n hU)
    fun k => (T.toMeasuredSubmoduleSystem.rel_bound_enn_real (sup_le_sup_right_le n (hAU k)) _).trans
      (T.toMeasuredSubmoduleSystem.rel_bound _ (le_sup_right_le_shift_under_scaling n _))
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (x_le_y_s_membership (lim n) (fun _ => le_rfl)
      fun k => (add_identity_s_membership n _).ge.trans (sup_le_sup_right (le (n + 1) k) _))
    (x_le_y_s_membership (tendsto_gt_rel_s_membership (lim (n + 1)) _) (fun _ => le_rfl) fun k => (add_identity_s_membership n _).le.trans (le n k))
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.subInProof n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem s_identity_s_membership_lattice_systems_and_degrees {s : Set (T.Sub ι)} (h : T.SubConditionClosedSubmoduleSystem s S) : T.subClosedSubmoduleSystem s = S := by
  have ex : ∃ S, T.SubConditionClosedSubmoduleSystem s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [subClosedSubmoduleSystem, dite_eq_left ex]
  exact le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem s_identity_strict_sup_le_sup_right_theory {s : Set (T.Sub ι)} (h : T.SubSubConditionCondition s S) : T.subLatticeSystemsAndDegrees s = S := by
  have ex : ∃ S, T.SubSubConditionCondition s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [subLatticeSystemsAndDegrees, dite_eq_left ex]
  exact le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)

theorem sub_condition_gt_rel {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.SubConditionClosedSubmoduleSystem (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel (A t) (T.subInProof φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := tendsto_bound_anti (A := fun k => A k) (fun k => hA k)
    fun k k' hk => anti (Nat.cast_le.2 hk)
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => s_bound hS (hA t) fun n => ?_,
    fun B hB le => s_bound hB hS fun n => ?_⟩, fun φ => ?_⟩
  · exact (is_admissible_refl_le n S).trans (((h n).1 ⌈t⌉₊).trans (sup_le_sup_right_le n (anti (Nat.le_ceil t))))
  · exact x_le_y_s_membership (h n).2 (fun k => (le _ ⟨k, rfl⟩).trans (is_admissible_refl_le n _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (T.toMeasuredSubmoduleSystem.rel_bound_enn_real ((anti (Nat.floor_le ht)).trans (is_admissible_refl_le _ _)) _).trans
      (T.toMeasuredSubmoduleSystem.rel_bound _ (shift_monotone_le (Nat.le_ceil φ) S))

theorem range_gt_rel_s_membership {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.SubSubConditionCondition (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel S (T.subInProof φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := tendsto_bound_monotone (A := fun k => A k) (fun k => hA k)
    (fun k k' hk => mono (Nat.cast_le.2 hk)) hU fun k => hAU k
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => s_bound (hA t) hS fun n => ?_,
    fun B hB le => s_bound hS hB fun n => ?_⟩, fun φ => ?_⟩
  · exact ((mono (Nat.le_ceil t)).trans (is_admissible_refl_le n _)).trans ((h n).1 ⌈t⌉₊)
  · exact x_le_y_s_membership (h n).2 (fun _ => is_admissible_refl_le n S) fun k => sup_le_sup_right_le n (le _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.toMeasuredSubmoduleSystem.rel_bound_enn_real (is_admissible_refl_le _ S) _).trans (T.toMeasuredSubmoduleSystem.rel_bound _
      ((shift_monotone_le (Nat.le_ceil φ) _).trans (sup_le_sup_right_le φ (mono (Nat.floor_le zero_le)))))

theorem rel_distinct_range_gt_rel (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (h_s_mem 0 hS)).1 (T.toMeasuredSubmoduleSystem.rel_bound_enn_real (is_admissible_refl_le 0 S) _)

theorem s_membership_lattice_systems_and_degrees (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, le, lim⟩ := tendsto_bound_s_membership (A := fun n => T.subInProof n S) (fun n => h_s_mem n hS)
    (fun n n' hn => shift_monotone_le (Nat.cast_le.2 hn) S) (ENNReal.add_ne_top.2 ⟨(T.fin _ (h_s_mem (0 : ℕ) hS)).1, h⟩)
    fun n => (T.rel_bound_trans _ (T.o.pow ι) _).trans
      (add_le_add_right (T.toMeasuredSubmoduleSystem.rel_bound _ (is_admissible_refl_le n S)) _)
  rwa [le_antisymm (x_le_y_s_membership lim (fun n => is_admissible_refl_le n S) fun _ => le_rfl) (s_bound (T.L_le_C ι hB) hS le)]

end ArithmeticProofFramework.StrictSupLeSupRightTheory
