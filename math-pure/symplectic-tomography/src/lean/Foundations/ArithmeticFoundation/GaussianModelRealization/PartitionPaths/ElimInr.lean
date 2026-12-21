-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.BinaryGaussianModel

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace ElimCondition
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem valuation_bound_iff {ω ω' : SampleSpace N} : coordinatePartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem iff_elim_condition {ω ω' : SampleSpace N} : outsidePartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem valuation_bound_bound (h : I ⊆ I') : coordinatePartition I' ≤ coordinatePartition I :=
  fun _ _ e => valuation_bound_iff.2 fun n hn => valuation_bound_iff.1 e n (h hn)

omit [DecidableEq N] in
theorem hn_le_in_proof (h : I ⊆ I') : outsidePartition I ≤ outsidePartition I' :=
  fun _ _ e => iff_elim_condition.2 fun n hn => iff_elim_condition.1 e n fun hn' => hn (h hn')

theorem mem_sdiff_le : outsidePartition I ≤ coordinatePartition (I' \ I) :=
  fun _ _ e => valuation_bound_iff.2 fun n hn => iff_elim_condition.1 e n (Finset.mem_sdiff.1 hn).2

theorem hn_mem_sdiff_le : coordinatePartition (I' \ I) ⊓ outsidePartition I' ≤ outsidePartition I := by
  intro ω ω' e
  refine iff_elim_condition.2 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact valuation_bound_iff.1 e.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
  · exact iff_elim_condition.1 e.2 n hn'

theorem mono_finite {x : PartitionPath N} (hx : x.IsFiltrationOn I) (h : I ⊆ I') : x.IsFiltrationOn I' where
  mono := hx.mono
  finite := hx.finite
  left := hx.left
  low := hx.low
  high := hx.high
  pos t ht := (valuation_bound_bound h).trans (hx.pos t ht)
  neg t ht := by
    have hoff : x t ≤ outsidePartition I := (hx.neg t ht).le.trans inf_le_right
    refine le_antisymm (le_inf le_sup_left (hoff.trans (hn_le_in_proof h))) ?_
    have h₁ : x.restrict I' t ≤ x.restrict I t := sup_le_sup_left (valuation_bound_bound h) _
    have h₂ : x.restrict I' t ≤ coordinatePartition (I' \ I) :=
      sup_le (hoff.trans mem_sdiff_le) (valuation_bound_bound Finset.sdiff_subset)
    refine le_trans ?_ (hx.neg t ht).ge
    exact le_inf (inf_le_left.trans h₁) ((inf_le_inf_right _ h₂).trans hn_mem_sdiff_le)

omit [DecidableEq N] in
theorem renaming_in_proof {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (h : I ⊆ I') : Renaming g I' := by
  refine ⟨fun ω => hn_le_in_proof h (hg.1 ω), fun ω ω' e => valuation_bound_iff.2 fun n hn => ?_⟩
  by_cases hn' : n ∈ I
  · exact valuation_bound_iff.1 (hg.2 ω ω' (valuation_bound_bound h e)) n hn'
  · rw [iff_elim_condition.1 (hg.1 ω) n hn', iff_elim_condition.1 (hg.1 ω') n hn', valuation_bound_iff.1 e n hn]

omit [DecidableEq N] in
theorem elim_inr_iff {g : Equiv.Perm (SampleSpace N)} {Y : SamplePartition N} {a b : SampleSpace N} :
    SamplePartition.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem elim_inr_eq_y (g : Equiv.Perm (SampleSpace N)) (Y : SamplePartition N) : SamplePartition.move g.symm (SamplePartition.move g Y) = Y := by
  ext a b
  rw [elim_inr_iff, elim_inr_iff, Equiv.symm_symm, g.symm_apply_apply, g.symm_apply_apply]

omit [DecidableEq N] in
theorem monotone_elim_inr (g : Equiv.Perm (SampleSpace N)) : Monotone (SamplePartition.move g) := fun _ _ h _ _ e => h e

def elimInrPartitionPaths (g : Equiv.Perm (SampleSpace N)) : SamplePartition N ≃o SamplePartition N :=
  Equiv.toOrderIso ⟨SamplePartition.move g, SamplePartition.move g.symm, elim_inr_eq_y g, elim_inr_eq_y g.symm⟩
    (monotone_elim_inr g) (monotone_elim_inr g.symm)

omit [DecidableEq N] in
theorem elim_inr_identity_elim_inr {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    elimInrPartitionPaths g (coordinatePartition I) = coordinatePartition I := by
  ext a b
  exact ⟨fun e => by simpa using hg.2 _ _ e, fun e => hg'.2 a b e⟩

omit [DecidableEq N] in
theorem elim_inr_identity_partition_paths {g : Equiv.Perm (SampleSpace N)} (hg' : Renaming g.symm I) : elimInrPartitionPaths g (outsidePartition I) = outsidePartition I := by
  ext a b
  exact ⟨fun e => (outsidePartition I).trans ((outsidePartition I).symm (hg'.1 a)) ((outsidePartition I).trans e (hg'.1 b)),
    fun e => (outsidePartition I).trans (hg'.1 a) ((outsidePartition I).trans e ((outsidePartition I).symm (hg'.1 b)))⟩

omit [DecidableEq N] in
theorem move_in_proof_elim_inr {x : PartitionPath N} (hx : x.IsFiltrationOn I) {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).IsFiltrationOn I where
  mono := (elimInrPartitionPaths g).monotone.comp hx.mono
  finite := by
    have := hx.finite.image (elimInrPartitionPaths g)
    rwa [← Set.range_comp] at this
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => congrArg (SamplePartition.move g) (h s hs)⟩
  low := hx.low.imp fun _ h => (congrArg (elimInrPartitionPaths g) h).trans (elimInrPartitionPaths g).map_bot
  high := hx.high.imp fun _ h => (congrArg (elimInrPartitionPaths g) h).trans (elimInrPartitionPaths g).map_top
  pos t ht := (elim_inr_identity_elim_inr hg hg').ge.trans ((elimInrPartitionPaths g).monotone (hx.pos t ht))
  neg t ht := by
    have := congrArg (elimInrPartitionPaths g) (hx.neg t ht)
    rwa [PartitionPath.restrict, map_inf, map_sup, elim_inr_identity_elim_inr hg hg', elim_inr_identity_partition_paths hg'] at this

theorem move_in_proof_partition_paths {x : PartitionPath N} (hx : x.IsFinitelySupportedFiltration) {g : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g)
    (hg' : IsRenaming g.symm) : (x.move g).IsFinitelySupportedFiltration := by
  obtain ⟨I, hx⟩ := hx
  obtain ⟨J, hg⟩ := hg
  obtain ⟨J', hg'⟩ := hg'
  refine ⟨I ∪ J ∪ J', move_in_proof_elim_inr (mono_finite hx ?_) (renaming_in_proof hg ?_) (renaming_in_proof hg' ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem empty_eq_top : coordinatePartition (∅ : Finset N) = ⊤ := top_le_iff.1 fun _ _ _ => valuation_bound_iff.2 (by simp)

omit [DecidableEq N] in
theorem empty_eq_bot_elim_inr : outsidePartition (∅ : Finset N) = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n => iff_elim_condition.1 e n (by simp)

omit [DecidableEq N] in
theorem aeval_iff_eq_bot (t : ℝ) : (PartitionPath.zero : PartitionPath N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [PartitionPath.zero, PartitionPath.F]

omit [DecidableEq N] in
theorem aeval_iff_elim_inr : (PartitionPath.zero : PartitionPath N).IsFiltrationOn ∅ where
  mono s t h := by
    rw [aeval_iff_eq_bot, aeval_iff_eq_bot]
    split_ifs with hs ht ht
    exacts [le_rfl, bot_le, absurd (h.trans ht) hs, le_rfl]
  finite := (Set.toFinite {⊥, ⊤}).subset (by rintro _ ⟨t, rfl⟩; rw [aeval_iff_eq_bot]; split_ifs <;> simp)
  left t := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [aeval_iff_eq_bot, aeval_iff_eq_bot, ite_eq_left ht, ite_eq_left (hs.2.trans ht)]⟩
    · exact ⟨t, ht, fun s hs => by
        rw [aeval_iff_eq_bot, aeval_iff_eq_bot, ite_eq_right ht.not_ge, ite_eq_right (by simpa using hs.1)]⟩
  low := ⟨0, by simp [aeval_iff_eq_bot]⟩
  high := ⟨1, by simp [aeval_iff_eq_bot]⟩
  pos t ht := by rw [SamplePartition.IsSupportedOn, aeval_iff_eq_bot, ite_eq_right ht.not_ge]; exact le_top
  neg t ht := by rw [empty_eq_bot_elim_inr, aeval_iff_eq_bot, ite_eq_left ht, inf_bot_eq]

end ElimCondition
end ArithmeticProofFramework
