-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.MulActionElimCondition

@[expose] public section



open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (vleft)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def valuation_bound_cone_ack_membership_ne (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ := ⨆ e, if s ≤ ξ e then logEquivPermRangeChainData T (.inr e) else 0

theorem log_nonneg_pow_le_log (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logEquivPermRangeChainData T v := Real.log_natCast_nonneg _

private theorem valuation_bound_nonneg (s : ℝ) : 0 ≤ valuation_bound_cone_ack_membership_ne T ξ s :=
  Real.iSup_nonneg fun e => by split_ifs; exacts [log_nonneg_pow_le_log T _, le_rfl]

private theorem antitone_valuation_bound : Antitone (valuation_bound_cone_ack_membership_ne T ξ) := fun s s' h =>
  ciSup_mono (Finite.bddAbove_range _) fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, log_nonneg_pow_le_log T _, le_rfl]

private theorem log_le_valuation_bound {s : ℝ} {e : E} (h : s ≤ ξ e) : logEquivPermRangeChainData T (.inr e) ≤ valuation_bound_cone_ack_membership_ne T ξ s :=
  le_trans (ite_eq_left h).ge (le_ciSup (f := fun e => if s ≤ ξ e then logEquivPermRangeChainData T (.inr e) else 0)
    (Finite.bddAbove_range _) e)

private theorem valuation_bound_bound_polynomial_log_bound {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, valuation_bound_cone_ack_membership_ne T ξ s) + (ξ e - m) * logEquivPermRangeChainData T (.inr e) ≤ ∫ s in (0 : ℝ)..ξ e, valuation_bound_cone_ack_membership_ne T ξ s := by
  have h1 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (μ := MeasureTheory.volume))
    (antitone_valuation_bound (T := T) (ξ := ξ)).intervalIntegrable fun s hs => log_le_valuation_bound hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (c := ξ e) antitone_valuation_bound.intervalIntegrable
    antitone_valuation_bound.intervalIntegrable]
  linarith

private theorem valuation_bound_le_ioi_log (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, valuation_bound_cone_ack_membership_ne T ξ s) / 2 ≤ ioiLog T ξ := by
  have h1 : ∫ s in Set.Ioi (0 : ℝ), valuation_bound_cone_ack_membership_ne T ξ s = ∫ s in (0 : ℝ)..Y, valuation_bound_cone_ack_membership_ne T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    simp [valuation_bound_cone_ack_membership_ne, fun e => ((hξ e).trans_lt hs').not_ge]
  have h2 : 0 ≤ ∫ s in m..Y, valuation_bound_cone_ack_membership_ne T ξ s := intervalIntegral.integral_nonneg hm fun s _ => valuation_bound_nonneg s
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) antitone_valuation_bound.intervalIntegrable
    antitone_valuation_bound.intervalIntegrable] at h1
  have h3 : ioiLog T ξ = (∫ s in Set.Ioi (0 : ℝ), valuation_bound_cone_ack_membership_ne T ξ s) / 2 := rfl
  linarith

theorem vleft_eq_pow_polynomial_log_bound {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    vleft ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [vleft_eq_dist_exists_flat]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL, add_comm, add_left_comm,
    add_assoc]

private theorem convex_hull_membership {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : EuclideanPlane) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlane)]) := by
  have e : (!₂[m, 0] : EuclideanPlane) = (m / m') • !₂[m', 0] := by
    have : m / m' * m' = m := div_mul_cancel_of_imp fun h' => le_antisymm (h' ▸ h) h0
    ext i
    fin_cases i <;> simp [this]
  rw [e]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (Set.mem_range_self (0 : Fin 3)))
    (subset_convexHull ℝ _ (Set.mem_range_self (2 : Fin 3)))
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩

private def setoidElimCondition (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (ElimCondition T)
  | .inl false => setoidInProof T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then setoidInProof T (.inr e) else ⊤

private theorem eval_identity_le_log_polynomial_log_bound (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    polynomialElimPos G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ L) (setoidElimCondition T ∅) ≤ logEquivPermRangeChainData T (.inl false) * L := by
  let κ : Bool ⊕ E → Setoid (ElimCondition T) := fun v => if v = .inl true then ⊥ else ⊤
  have h0 := value_nonpos_integral_identity G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ L) (κ := κ) (.inl true) fun p hp => ite_eq_right hp
  have tell := integral_identity_bound_tell_setoid G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ L) (κ := κ) (σ := setoidInProof T (.inl false))
    (singleton_nonempty (.inl true)) (by simp [κ]) {.inl false}
  have loc_post_node := inr_le G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ L) (κ := setoid_tell_setoid κ {.inl false} (setoidInProof T (.inl false)))
    (κ' := setoidElimCondition T ∅) (by rintro ((_ | _) | e) <;> simp [setoid_tell_setoid, κ, setoidElimCondition])
  have h1 : integralIdentity (inlInrEquivPermRangeChainData ξ L) ({.inl false} ∪ {.inl true}) ≤ vleft ![0, !₂[0, L], !₂[0, 0]] :=
    integral_identity_le_vleft fun p hp => subset_convexHull ℝ _ <| by
      rcases mem_union.1 hp with hp | hp <;> rw [mem_singleton.1 hp]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h2 : 0 ≤ integralIdentity (inlInrEquivPermRangeChainData ξ L) {.inl true} := vleft_eq_integral_identity _ _ ▸ vleft_nonneg _
  rw [vleft_eq_pow_polynomial_log_bound hL, abs_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL] at h1
  rw [← log_eq_submodule_card] at tell
  nlinarith [log_nonneg_pow_le_log T (.inl false)]

private theorem eval_identity_bound_polynomial_log_bound (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : inlInrEquivPermRangeChainData ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (hInrBound : setoidElimCondition T D u ≤ setoidInProof T (.inr e)) :
    polynomialElimPos G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ L) (setoidElimCondition T (insert e D)) ≤ polynomialElimPos G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ L) (setoidElimCondition T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * logEquivPermRangeChainData T (.inr e) := by
  have tell := integral_identity_bound_tell_setoid G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ L) (κ := setoidElimCondition T D) (σ := setoidInProof T (.inr e))
    (S := {.inl false, .inl true, u}) (insert_nonempty ..) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [setoid_bound_convex_hull_perimeters h e, bot_le, hInrBound]) {.inr e}
  have loc_post_node := inr_le G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ L) (κ := setoid_tell_setoid (setoidElimCondition T D) {.inr e} (setoidInProof T (.inr e)))
    (κ' := setoidElimCondition T (insert e D)) <| by
      rintro ((_ | _) | e')
      · simp [setoid_tell_setoid, setoidElimCondition]
      · simp [setoid_tell_setoid, setoidElimCondition]
      · by_cases he : e' = e <;> simp [setoid_tell_setoid, setoidElimCondition, he]
  have h1 : integralIdentity (inlInrEquivPermRangeChainData ξ L) ({.inr e} ∪ {.inl false, .inl true, u}) ≤ vleft ![0, !₂[0, L], !₂[ξ e, 0]] :=
    integral_identity_le_vleft fun p hp => by
      simp only [mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩,
        hu ▸ convex_hull_membership h0 hm]
  have h2 : vleft ![0, !₂[0, L], !₂[m, 0]] ≤ integralIdentity (inlInrEquivPermRangeChainData ξ L) {.inl false, .inl true, u} :=
    vleft_le_integral_identity fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp, rfl⟩, ⟨.inl true, by simp, rfl⟩, ⟨u, by simp, hu⟩]
  rw [vleft_eq_pow_polynomial_log_bound hL, abs_of_nonneg (h0.trans hm)] at h1
  rw [vleft_eq_pow_polynomial_log_bound hL, abs_of_nonneg h0] at h2
  rw [← log_eq_submodule_card] at tell
  nlinarith [log_nonneg_pow_le_log T (.inr e)]

theorem log_bound_polynomial_log_bound (h : EquivPermRangeChainData T ξ Y Γ ρ) (e : E) : logEquivPermRangeChainData T (.inr e) ≤ logEquivPermRangeChainData T (.inl false) := by
  rw [log_eq_submodule_card, log_eq_submodule_card]
  exact submodule_card_bound (setoid_bound_convex_hull_perimeters h e)

private theorem m_le_setoid (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), inlInrEquivPermRangeChainData ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ setoidElimCondition T D u ≤ setoidInProof T (.inr e)) ∧
      polynomialElimPos G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ L) (setoidElimCondition T D) ≤
        logEquivPermRangeChainData T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 + (∫ s in (0 : ℝ)..m, valuation_bound_cone_ack_membership_ne T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, by ext i; fin_cases i <;> rfl, le_rfl, h.valueNonnegBoxStartData,
      fun e _ => ⟨(h.range e).1, setoid_bound_convex_hull_perimeters h e⟩, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    linarith [eval_identity_le_log_polynomial_log_bound (T := T) (ξ := ξ) G hL]
  | insert e D _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hnext, ih⟩ := ih
    obtain ⟨hm, hInrBound⟩ := hnext e hmax
    refine ⟨.inr e, ξ e, rfl, (h.range e).1, (h.range e).2, fun e' heImpl => ?_, ?_⟩
    · have hee' := heImpl e (mem_insert_self ..)
      exact ⟨hee', by simpa [setoidElimCondition] using setoid_bound_mul_action_elim_condition h hee'⟩
    · have hs : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ e ^ 2) := by gcongr
      nlinarith [eval_identity_bound_polynomial_log_bound h G hL D e hu h0 hm hInrBound, valuation_bound_bound_polynomial_log_bound (T := T) hm,
        mul_le_mul_of_nonneg_left (log_bound_polynomial_log_bound h e) (sub_nonneg.2 hs)]

theorem polynomial_le_log_polynomial_log_bound (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ L)) ≤
      L * logEquivPermRangeChainData T (.inl false) + ioiLog T ξ + logEquivPermRangeChainData T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hY, -, hle⟩ := m_le_setoid h G hL.le univ
  have loc_post_node := inr_le G (evalIdentityPostNode T) (inlInrEquivPermRangeChainData ξ L) (κ := setoidElimCondition T univ) (κ' := setoidInProof T)
    (by rintro ((_ | _) | e) <;> simp [setoidElimCondition])
  have hs : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) := (pow_bound_in_proof_exists_flat hL).2.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_left hs (log_nonneg_pow_le_log T (.inl false))
  have e : logEquivPermRangeChainData T (.inl false) * Y ^ 2 / (4 * L) = logEquivPermRangeChainData T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by ring
  rw [polynomial_eq_eval_identity, e]
  linarith [valuation_bound_le_ioi_log (T := T) (fun e => (h.range e).2) h0 hY]

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
