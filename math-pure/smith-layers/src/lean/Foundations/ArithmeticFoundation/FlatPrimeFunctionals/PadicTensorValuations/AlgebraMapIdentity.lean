-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.NegMulLog

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.NegMulLogDivAtTopTheory
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ}

theorem filter_in_proof_algebra_map_identity : ∀ᶠ p in filterFlatEvaluations, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [filterFlatEvaluations, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem tendsto_gt_filter : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) filterFlatEvaluations atTop := by
  refine tendsto_atTop.2 fun a => ?_
  rw [filterFlatEvaluations, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with L hL
  exact Eventually.of_forall fun _ => hL

theorem filter_bound_algebra_map_identity : (ultrafilterInProof : Filter (ℕ × ℕ)) ≤ filterFlatEvaluations := Ultrafilter.of_le _

theorem tendsto_gt_algebra_map_identity (K : ℝ) : Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) ultrafilterInProof (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_gt_filter.mono_left filter_bound_algebra_map_identity)

omit [Fintype ρ] [Fintype κ] in
theorem is_admissible_in_proof_algebra_map_identity {s : FilteredColumnSystem BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsAdmissible Q) (β : κ → ℝ) :
    (s.withShifts β).IsAdmissible Q := hs

theorem integral_in_proof_algebra_map_identity {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    Integral (zMemRange c T n τ) := by
  intro z
  unfold zMemRange
  split_ifs
  · exact hT.finrank_eq_submodule n z
  · exact ⟨0, by simp⟩

omit [DecidableEq ρ] in
theorem card_s_sup_eq_zero [IsEmpty ρ] (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) (L : ℝ) :
    cardSSup φ s I j L = 0 := by simp [cardSSup]

theorem is_empty_or_nonempty_mul_le_mul_of_nonneg_le {φ ψ : GNonnegMonoGNonnegData (MoveCarrier E)} {s : FilteredColumnSystem BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsAdmissible Q) {j : ℕ}
    (hj : #I ≤ j) (L : ℝ) (h : ∀ {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : cardSSup φ s I j L ≤ cardSSup ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [card_s_sup_eq_zero]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _)
  exact φ.s_sup_bound_g_nonneg_mono_g_nonneg_data ψ (value_ne_zero_inl_inr_identity hs hj) _ fun n τ hτ =>
    h _ (integral_in_proof_algebra_map_identity _ (integral_in_proof_inl_inr_identity s j) n τ) hτ

omit [DecidableEq ρ] in
theorem sum_sum_type_sum_sub_distrib (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) :
    gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInlInr s I E j) τ =
      ∑ i, inlInrCard τ i * s.β i - ∑ i, inlInrCard τ i * ioiLogUniv (s.x i) I j := by
  simp [gNonneg, Fintype.sum_sum_type, inlInlInr, ← sum_sub_distrib, mul_sub, mul_comm]

def logCardAlgebraMapIdentity (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : MoveCarrier E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (moveCarrier s I E j n τ) - ∑ i, inlInrCard τ i * ioiLogUniv (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + submoduleRatFunc I j)

theorem card_bound_algebra_map_identity (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) {j n : ℕ} (L : ℝ) {τ : MoveCarrier E → κ ⊕ ρ → ℕ} (hn : 0 < n)
    (h : moveCarrier s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (logCardAlgebraMapIdentity φ s I j L n τ + ∑ i, inlInrCard τ i / n * β i) ≤ cardSSup φ (s.withShifts β) I j L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := φ.add_le_s_sup (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (inlInlInr (s.withShifts β) I E j) (tendstoGtElimDistinct s I E j) n τ h
  rw [sum_sum_type_sum_sub_distrib, ← inl_identity_inl_inr_identity, ← div_le_iff₀' hn'] at h1
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [logCardAlgebraMapIdentity, div_mul_eq_mul_div, ← sum_div]
  change (_ + (∑ i, inlInrCard τ i * β i - ∑ i, inlInrCard τ i * ioiLogUniv (s.x i) I j)) / _ ≤
    φ.sSupGNonnegSSup (tendstoGtElimDistinct (s.withShifts β) I E j) _ at h1
  rw [add_div, sub_div] at h1
  rw [sub_div]
  linarith

theorem log_pos_algebra_map_identity (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧ C * Real.log (n + 1) ≤ η * n := by
  have h1 : Tendsto (fun n : ℕ => C * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 1 / (1 * ((n : ℝ) + 1) + -1)) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h2
  obtain ⟨n, hn, hn0Impl⟩ := ((h1.eventually (gt_mem_nhds (by simpa using hη))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, hn0Impl, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hn0Impl)] at hn
  exact hn.le

structure PosTopCardEventuallyCurryIffData (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : MoveCarrier E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : moveCarrier s I E j n τ ≠ 0
  top : cardSSup φ s I j L ≤ Fintype.card ρ * (logCardAlgebraMapIdentity φ s I j L n τ + ∑ i, inlInrCard τ i / n * s.β i + 1 / L)

theorem log_bound_algebra_map_identity [Nonempty ρ] (φ : GNonnegMonoGNonnegData (MoveCarrier E)) {s : FilteredColumnSystem BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsAdmissible Q)
    {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, PosTopCardEventuallyCurryIffData φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  set G := φ.G * ∑ _v : MoveCarrier E, (Fintype.card (κ ⊕ ρ) : ℝ)
  obtain ⟨n, hn, differentiableOnEqExp⟩ := log_pos_algebra_map_identity (max C G) (one_div_pos.2 hL)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  obtain ⟨τ, hτ, htop⟩ := φ.coeff_distinct (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (inlInlInr s I E j) (value_ne_zero_inl_inr_identity hs hj) n
  refine ⟨n, τ, ⟨hn, hτ, mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩, ?_⟩
  · rw [sum_sum_type_sum_sub_distrib, ← inl_identity_inl_inr_identity, ← mul_assoc] at htop
    have h1 := htop.trans (add_le_add_right ((mul_le_mul_of_nonneg_right (le_max_right C G) hl).trans differentiableOnEqExp) _)
    rw [← le_div_iff₀' hn', add_div, mul_div_cancel_right₀ _ hn'.ne', add_div, sub_div] at h1
    simp only [logCardAlgebraMapIdentity, div_mul_eq_mul_div, ← sum_div, sub_div]
    linarith
  · rw [div_eq_mul_one_div, mul_comm (n : ℝ)]
    exact (mul_le_mul_of_nonneg_right (le_max_left C G) hl).trans differentiableOnEqExp

structure MatrixSuppRowEventuallyCurryIffData (v : Matrix ρ κ ℤ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = inlInrPadicTensorValuations τ r
  col : ∀ i, ∑ r, π r i = inlInrCard τ i

theorem exists_ne_iff_zero_apply {s : FilteredColumnSystem BinaryIndex ρ κ} {j n : ℕ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ} (h : moveCarrier s I E j n τ ≠ 0) :
    ∃ π, MatrixSuppRowEventuallyCurryIffData s.v τ π := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  simp only [zMemRange, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hτ, hz⟩ := hz
  have hm (m : Fin n) : ∃ r i ω, (fun v => z v m) = inlLab s I E j r i ω ∧ s.v r i ≠ 0 := by
    obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero (prod_ne_zero_iff.1 hz m (mem_univ m))
    obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    exact ⟨r, i, ω, by simpa using h3⟩
  choose r i ω eventuallyCurryIff hvImpl using hm
  have hr (m : Fin n) : (z (.inl true) m).1 = .inr (r m) := congrArg Prod.fst (congrFun (eventuallyCurryIff m) _)
  have hi (m : Fin n) : (z (.inl false) m).1 = .inl (i m) := congrArg Prod.fst (congrFun (eventuallyCurryIff m) _)
  refine ⟨fun a c => #{m | r m = a ∧ i m = c}, fun a c h0 => ?_, fun a => ?_, fun c => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => hvImpl m ?_)
    rw [hm.1, hm.2, h0]
  · rw [inlInrPadicTensorValuations, ← hτ, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun c _ => congrArg card (by ext m; simp [hr])
  · rw [inlInrCard, ← hτ, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun a _ => congrArg card (by ext m; simp [hi, and_comm])

def algebraMapIdentityPadicTensorValuations (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section algebraMapIdentityPadicTensorValuations
variable {s : FilteredColumnSystem BinaryIndex ρ κ} {j n : ℕ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem MatrixSuppRowEventuallyCurryIffData.sum_identity_matrix_supp_row_eventually_curry_iff_data (h : MatrixSuppRowEventuallyCurryIffData s.v τ π) (r : ρ) : ∑ i, algebraMapIdentityPadicTensorValuations π n r i = inlInrPadicTensorValuations τ r / n := by
  simp only [algebraMapIdentityPadicTensorValuations, ← sum_div, ← h.row, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem MatrixSuppRowEventuallyCurryIffData.sum_identity_algebra_map_identity (h : MatrixSuppRowEventuallyCurryIffData s.v τ π) (i : κ) : ∑ r, algebraMapIdentityPadicTensorValuations π n r i = inlInrCard τ i / n := by
  simp only [algebraMapIdentityPadicTensorValuations, ← sum_div, ← h.col, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem MatrixSuppRowEventuallyCurryIffData.neg_mul_log_identity (h : MatrixSuppRowEventuallyCurryIffData s.v τ π) :
    negMulLogInProof (algebraMapIdentityPadicTensorValuations π n) = ∑ r, Real.negMulLog (inlInrPadicTensorValuations τ r / n) := by
  simp only [negMulLogInProof, h.sum_identity_matrix_supp_row_eventually_curry_iff_data]

theorem MatrixSuppRowEventuallyCurryIffData.unfold_supp (h : MatrixSuppRowEventuallyCurryIffData s.v τ π) (hn : 0 < n) (h0 : moveCarrier s I E j n τ ≠ 0) :
    MatrixSuppTotalNegMulLogData s.v (algebraMapIdentityPadicTensorValuations π n) := by
  classical
  refine ⟨fun r i => by unfold algebraMapIdentityPadicTensorValuations; positivity, fun r i hvImpl => by simp [algebraMapIdentityPadicTensorValuations, h.supp r i hvImpl], ?_⟩
  simp only [h.sum_identity_matrix_supp_row_eventually_curry_iff_data, ← sum_div]
  rw [← Nat.cast_sum, (inl_inr_identity_filtered_column_system h0).2, div_self (by exact_mod_cast hn.ne')]
end algebraMapIdentityPadicTensorValuations

end ArithmeticProofFramework.FlatRealization.NegMulLogDivAtTopTheory
