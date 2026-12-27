-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem RealValuedLattice.sub_strict_bound_lub_dir {L : Type*} [Lattice L] [RealValuedLattice L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, hvImpl⟩ := RealValuedLattice.exists_is_lub dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => RealValuedLattice.strict_monotone_le (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := hvImpl.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem}

structure DerivationIntermediateFieldCondition (T : ClosedSubmoduleSystem) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.BoundedDegreeImpl n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  finrankEqSubmodule : ∀ n ∈ P, ∀ ϑ, T.scale ϑ n ∈ P
  ne : P.Nonempty

theorem n_identity_mem : T.o ∈ T.L Unit := n_identity T.o ▸ T.pow_mem Unit
theorem lub_mem : T.o ∈ T.C Unit := T.L_le_C Unit n_identity_mem

theorem BoundedDegreeImpl.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.BoundedDegreeImpl n φ) (le : φ ≤ φ') : T.BoundedDegreeImpl n φ' :=
  ⟨(sub_add_cancel_sub_nonneg_le le lub_mem).trans h.1, h.2.trans (sub_add_cancel_sub_nonneg_le (neg_le_neg le) lub_mem)⟩

theorem rel_eq_integral_identity {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.toLatticeSystem.logIndex S - T.toLatticeSystem.logIndex S' := by
  rw [← comap_distinct_eq_integral_identity hS hS', comapDistinct, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]

theorem shift_identity_lub_dir (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.scale (-s) x.pt.1 := by
  rw [T.scale_eq_shift_neg, neg_neg]
  rfl

theorem Action.app_identity_lub_dir {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) {I ι : Type} [Fintype ι] {f : I → T.Sub ι}
    {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι) (h : IsLUB (Set.range f) n)
    (h' : IsLUB (Set.range fun i => a.app g (f i)) n') : n' = a.app g n := by
  have back : a.app g (a.app g⁻¹ n') = n' := by rw [← a.mul _ _ _ hn', mul_inv_cancel, a.one _ hn']
  refine le_antisymm (h'.2 (Set.forall_mem_range.2 fun i => (a.valuation_iff_comap g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  rw [← back]
  refine (a.valuation_iff_comap g hn (a.mem _ _ hn')).2 (h.2 (Set.forall_mem_range.2 fun i => ?_))
  exact (a.valuation_iff_comap g (hf i) (a.mem _ _ hn')).1 (back.symm ▸ h'.1 ⟨i, rfl⟩)

namespace DerivationIntermediateFieldCondition
variable {P : Set (T.Sub Unit)} (h : T.DerivationIntermediateFieldCondition P)
include h

theorem x_mem_algebraic_independent {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.scale (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, hLeLubDir⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, hLub, hψ, hEvalEqZeroLubDir⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.BoundedDegreeImpl n ψ := fun n h₁ h₂ =>
    ⟨(sub_add_cancel_sub_nonneg_le hEvalEqZeroLubDir lub_mem).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (sub_add_cancel_sub_nonneg_le (neg_le_neg hψ) lub_mem)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le hLeLubDir⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have neZeroLubDir : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, hLeLubDir⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    RealValuedLattice.sub_strict_bound_lub_dir dir neZeroLubDir isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := mv_polynomial_identity_cmp_pure n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (dist_le_rel x x' (bdd _ hLeLubDir le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.rel_eq_zero_of_le up, rel_eq_integral_identity x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt

theorem closure_membership_step_rank_integrals {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    geodesicPoint x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := L2Point.is_lub_gt_shift x x' hτ
  have mem : ∀ s : ℝ, (ShiftLattice.shift (τ * s) x.pt ⊓ ShiftLattice.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (shift_identity_lub_dir (τ * s) x ▸ h.finrankEqSubmodule _ hx _) _ (shift_identity_lub_dir (-(1 - τ) * s) x' ▸ h.finrankEqSubmodule _ hx' _)
  refine h.x_mem_algebraic_independent (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, h_s_tendsto_mem _ n_identity_mem⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.monotone_gt_shift (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [ShiftLattice.shift_eq_a] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.monotone_gt_shift (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [ShiftLattice.shift_eq_a] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)

theorem closure_membership_lub_dir : IsClosedConvexNonempty (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, hMemClosureIffSeqLimitLubDir⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', hHaMemClosureIffSeqLimit⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (tendsto_gt_priority_normed_add_comm_group hMemClosureIffSeqLimitLubDir hHaMemClosureIffSeqLimit tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.closure_membership_step_rank_integrals (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := mv_polynomial_identity_cmp_pure (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩

theorem x_mem_closure {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.toLatticeSystem.logIndex x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toLatticeSystem.logIndex x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : ShiftLattice.rank (T.L Unit) = 1 := Nat.cast_one
  have integralIdentity : Tendsto (fun i => (a i).integralIdentity) atTop (𝓝 0) := h0 ▸ (L2Point.continuous_integral_identity.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).integralIdentity)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using integralIdentity.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, L2Point.dist_identity_isometry, rank]
    simp
  · exact (shift_identity_lub_dir _ _ ▸ h.finrankEqSubmodule _ (ha i) _ :)
  · change ((a i).shift (-(a i).integralIdentity)).integralIdentity = 0
    rw [L2Point.integral_identity_identity_l2_point, rank, mul_one, add_neg_cancel]
end DerivationIntermediateFieldCondition

end ClosedSubmoduleSystem
end ArithmeticProofFramework
