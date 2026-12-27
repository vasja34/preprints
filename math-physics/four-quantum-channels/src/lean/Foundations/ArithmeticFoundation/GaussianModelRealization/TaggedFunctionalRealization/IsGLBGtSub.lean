-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory

theorem is_glb_gt_rel {L : Type*} [SemilatticeInf L] [OrderTop L] (rel : L → L → ℝ≥0∞)
    (mono : ∀ {A A'} B, A ≤ A' → rel A B ≤ rel A' B) (anti : ∀ A {B B'}, B ≤ B' → rel A B' ≤ rel A B)
    (add : ∀ {A B C}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C) (strict : ∀ {A B}, rel A B = 0 → A ≤ B)
    (down : ∀ A : ℕ → L, Antitone A → (⨆ n, rel (A 0) (A n)) ≠ ∞ →
      ∃ G, (∀ n, rel G (A n) = 0) ∧ Tendsto (fun n => rel (A n) G) atTop (𝓝 0))
    (s : Set L) (B A₀ : L) (h₀ : A₀ ∈ s) (hB : ∀ A ∈ s, B ≤ A) (hfin : rel A₀ B ≠ ∞) :
    ∃ G, IsGLB s G ∧ ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset L, (t : Set L) ⊆ s ∧ rel (t.inf id) G ≤ ε := by
  classical
  let f : {t : Finset L // (t : Set L) ⊆ s} → ℝ≥0∞ := fun t => rel (t.1.inf id) B
  have hNeInProof : Nonempty {t : Finset L // (t : Set L) ⊆ s} := ⟨⟨∅, by simp⟩⟩
  obtain ⟨u, -, lim, hu⟩ := exists_seq_tendsto_sInf (Set.range_nonempty f) (OrderBot.bddBelow _)
  choose t ht using hu
  set m := sInf (Set.range f)
  have natAbsLeSubgroup : ∀ T : Finset L, (T : Set L) ⊆ s → m ≤ rel (T.inf id) B := fun T hT => sInf_le ⟨⟨T, hT⟩, rfl⟩
  have hMNeNeTopOfLeNeTop : m ≠ ∞ := ne_top_of_le_ne_top hfin (by simpa using natAbsLeSubgroup {A₀} (by simpa using h₀))
  let T : ℕ → Finset L := fun n => insert A₀ ((range (n + 1)).biUnion fun k => (t k).1)
  have hT : ∀ n, (T n : Set L) ⊆ s := fun n A hA => by
    rcases mem_insert.1 (mem_coe.1 hA) with rfl | hA
    · exact h₀
    · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hA
      exact (t k).2 hk
  have low : ∀ T : Finset L, (T : Set L) ⊆ s → B ≤ T.inf id := fun T hT => Finset.le_inf fun A hA => hB A (hT hA)
  have hAntitoneEqInfMono : Antitone fun n => (T n).inf id := fun n n' h => inf_mono <| insert_subset_insert _ <|
    biUnion_subset_biUnion_of_subset_left _ (range_subset_range.2 (Nat.succ_le_succ h))
  have le_u : ∀ n, rel ((T n).inf id) B ≤ u n := fun n => (ht n) ▸ mono B (inf_mono fun A hA =>
    mem_insert_of_mem (mem_biUnion.2 ⟨n, self_mem_range_succ n, hA⟩))
  obtain ⟨G, hG, is_open_mem_target⟩ := down _ hAntitoneEqInfMono <| ne_top_of_le_ne_top hfin <| iSup_le fun n =>
    (le_self_add.trans (add (low _ (hT n)) (hAntitoneEqInfMono (Nat.zero_le n))).ge).trans
      (mono B (inf_le (f := id) (mem_insert_self _ _)))
  refine ⟨G, ⟨fun A hA => ?_, fun H hH => ?_⟩, fun ε hε => ?_⟩
  ·
    have sub : ∀ n, ((insert A (T n) : Finset L) : Set L) ⊆ s := fun n => by
      rw [coe_insert]; exact Set.insert_subset hA (hT n)
    have step : ∀ n, rel G A + m ≤ u n := fun n =>
      calc rel G A + m ≤ rel ((T n).inf id) (A ⊓ (T n).inf id) + rel (A ⊓ (T n).inf id) B :=
            add_le_add ((mono A (strict (hG n))).trans (anti _ inf_le_left)) (by simpa using natAbsLeSubgroup _ (sub n))
        _ = rel ((T n).inf id) B := (add (le_inf (hB A hA) (low _ (hT n))) inf_le_right).symm
        _ ≤ u n := le_u n
    have : rel G A + m ≤ 0 + m := by simpa using ge_of_tendsto' lim step
    exact strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right hMNeNeTopOfLeNeTop).1 this))
  · exact strict (le_zero_iff.1 (ge_of_tendsto' is_open_mem_target fun n => mono G (Finset.le_inf fun A hA => hH (hT n hA))))
  · obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 is_open_mem_target) ε hε).exists
    exact ⟨T n, hT n, hn⟩

variable (M : CompleteMeasuredSubmoduleSystem.{0} ℚ) {ι : Type} [Fintype ι]

theorem is_glb_gt_sub (s : Set (M.toSubmoduleSystem.Sub ι)) (B A₀ : M.toSubmoduleSystem.Sub ι) (h₀ : A₀ ∈ s) (hB : ∀ A ∈ s, B ≤ A)
    (hfin : M.rel A₀ B ≠ ∞) : ∃ G, IsGLB s G ∧ ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (M.toSubmoduleSystem.Sub ι),
      (t : Set _) ⊆ s ∧ M.rel (t.inf id) G ≤ ε :=
  is_glb_gt_rel M.rel (fun B h => M.rel_bound_enn_real h B) M.rel_bound M.rel_add M.strict M.complete.down
    s B A₀ h₀ hB hfin

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
