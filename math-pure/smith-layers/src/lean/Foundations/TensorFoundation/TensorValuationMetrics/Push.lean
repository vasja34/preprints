-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.ValueEqZero

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset


variable {K V W X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ : DerivationConstLinOrdCases K V → ℝ}

def up (f : V → W) (T : (V → X) → K) (z : W → X) : K := T fun v => z (f v)

lemma SubmoduleAddSubmonoid.ext' (h : SubmoduleAddSubmonoid φ) (f : V → W) (σ : W → V) (hσ : ∀ v, σ (f v) = v) (B : DerivationConstLinOrdCases K W → ℝ)
    (B1Impl : B 1 = 1) (matrixSublatticeBotTopIciData : ∀ S T, B (S * T) = B S * B T)
    (BbImpl : ∀ (T : DerivationConstLinOrdCases K V) S, MeasureSubgroupEquivCondition (up f T.f) S.f → φ T ≤ B S) :
    ∃ φ' : DerivationConstLinOrdCases K W → ℝ, SubmoduleAddSubmonoid φ' ∧ (∀ S, 0 < B S → φ' S ≤ B S) ∧
      ∀ T : DerivationConstLinOrdCases K V, φ T ≤ φ' (matrixSubIsClosedIInter (up f T.f)) := by
  let E : DerivationConstLinOrdCases K W → Set ℝ := fun U =>
    {r | ∃ (T : DerivationConstLinOrdCases K V) (S : DerivationConstLinOrdCases K W), 0 < B S ∧ MeasureSubgroupEquivCondition (up f T.f) (kroneckerMapEqTrace U.f S.f) ∧ r = φ T / B S}
  have hi : ∀ U (T : DerivationConstLinOrdCases K V) S, 0 < B S → MeasureSubgroupEquivCondition (up f T.f) (kroneckerMapEqTrace U.f S.f) → φ T ≤ sSup (E U) * B S :=
    fun U T S hS R => by
      rw [← div_le_iff₀ hS]
      refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, R, rfl⟩
      rintro _ ⟨T, S, hS, R, rfl⟩
      rw [div_le_iff₀ hS, ← matrixSublatticeBotTopIciData]; exact BbImpl T (U * S) R
  have z0 : ∀ U : DerivationConstLinOrdCases K W, MeasureSubgroupEquivCondition (up f (0 : (V → Empty) → K)) (kroneckerMapEqTrace U.f (1 : DerivationConstLinOrdCases K W).f) := fun U =>
    ⟨0, fun x => (x default).elim⟩
  have lo : ∀ U b, (∀ (T : DerivationConstLinOrdCases K V) S, 0 < B S → MeasureSubgroupEquivCondition (up f T.f) (kroneckerMapEqTrace U.f S.f) → φ T ≤ b * B S) →
      sSup (E U) ≤ b := fun U b H => csSup_le ⟨_, matrixSubIsClosedIInter _, 1, by simp [B1Impl], z0 U, rfl⟩ (by
    rintro _ ⟨T, S, hS, R, rfl⟩; rw [div_le_iff₀ hS]; exact H T S hS R)
  have nn : ∀ U, 0 ≤ sSup (E U) := fun U => by
    simpa [B1Impl, h.zero] using hi U (matrixSubIsClosedIInter _) 1 (by simp [B1Impl]) (z0 U)
  have hψ : ProjectiveVarietiesConditionSubIsClosedIInter fun U => sSup (E U) := ⟨fun S T H => lo _ _ fun T' S' hS R =>
      hi T T' S' hS (R.trans (H.mul (MeasureSubgroupEquivCondition.refl_impl _))),
    fun X _ F G => lo _ _ fun T S hS ⟨A, hA⟩ => by
      rcases isEmpty_or_nonempty T.X with e | ⟨⟨x0⟩⟩
      · have : T = matrixSubIsClosedIInter (0 : (V → T.X) → K) := congrArg matrixSubIsClosedIInter (Subsingleton.elim T.f 0)
        rw [this, h.zero]; exact mul_nonneg (add_nonneg (nn _) (nn _)) hS.le
      let c : ((W → X) → K) → (V → T.X) → K := fun F x => ∑ y : W → X × S.X,
        (∏ v, A v (if f (σ v) = v then x (σ v) else x0) (y v)) * kroneckerMapEqTrace F S.f y
      have hc : ∀ F, MeasureSubgroupEquivCondition (up f (c F)) (kroneckerMapEqTrace F S.f) := fun F =>
        ⟨fun v s => A v (if f (σ v) = v then s else x0), fun x => sum_congr rfl fun y _ => by
          congr 1; refine prod_congr rfl fun v _ => ?_
          by_cases q : f (σ v) = v <;> simp [q]⟩
      have : T = matrixSubIsClosedIInter (c F + c G) := congrArg matrixSubIsClosedIInter (funext fun x => by
        have := hA fun v => if f (σ v) = v then x (σ v) else x0
        simp only [up, hσ, if_true] at this
        rw [this]; simp [c, kroneckerMapEqTrace, add_mul, mul_add, sum_add_distrib])
      have a := h.add _ (c F) (c G)
      rw [← this] at a
      linarith [hi (matrixSubIsClosedIInter F) (matrixSubIsClosedIInter (c F)) S hS (hc F), hi (matrixSubIsClosedIInter G) (matrixSubIsClosedIInter (c G)) S hS (hc G)],
    fun X _ => le_antisymm (lo _ _ fun T S hS ⟨A, hA⟩ => by
      have : T = matrixSubIsClosedIInter (0 : (V → T.X) → K) := congrArg matrixSubIsClosedIInter (funext fun x => by
        simpa [up, hσ, kroneckerMapEqTrace] using hA fun v => x (σ v))
      rw [this, h.zero, zero_mul]) (nn _)⟩
  obtain ⟨φ', h', H⟩ := hψ.aeval_identity_sub_is_closed_i_inter (le_antisymm (lo _ _ fun T S hS R => by
      simpa [matrixSublatticeBotTopIciData, B1Impl] using BbImpl T (1 * S) R) (by
      simpa [B1Impl, h.one] using hi 1 1 1 (by simp [B1Impl])
        (MeasureSubgroupEquivCondition.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    ({r | ∃ S, 0 < B S ∧ r = (1, S, B S, 1)} ∪ {r | ∃ T, r = (φ T, 1, 1, matrixSubIsClosedIInter (up f T.f))}) (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U
      · rw [one_mul]
        refine lo _ _ fun T S' hS' R => (hi (1 * U) T (S * S') (by rw [matrixSublatticeBotTopIciData]; positivity) (R.trans
          (MeasureSubgroupEquivCondition.sub' (S := kroneckerMapEqTrace (kroneckerMapEqTrace S.f U.f) S'.f) (T := kroneckerMapEqTrace (kroneckerMapEqTrace (1 : DerivationConstLinOrdCases K W).f U.f) (kroneckerMapEqTrace S.f S'.f))
          (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
            show _ * _ * _ = 1 * _ * (_ * _); ring))).trans (le_of_eq ?_)
        rw [matrixSublatticeBotTopIciData]; ring
      · rw [one_mul]
        rcases (h.value_nonneg_labelled_tensor T).eq_or_lt with h0 | h0
        · simpa [← h0] using nn _
        simp only
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS R => ?_
        rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul]
        exact hi (matrixSubIsClosedIInter (up f T.f) * U) (T * T') S hS (((MeasureSubgroupEquivCondition.refl_impl (up f T.f)).mul R).trans
          (MeasureSubgroupEquivCondition.sub' (S := kroneckerMapEqTrace (up f T.f) (kroneckerMapEqTrace (kroneckerMapEqTrace (1 : DerivationConstLinOrdCases K W).f U.f) S.f))
          (T := kroneckerMapEqTrace (kroneckerMapEqTrace (up f T.f) U.f) S.f) (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
            show _ * (1 * _ * _) = _ * _ * _; ring)))
  exact ⟨φ', h', fun S hS => by simpa [h'.one] using H _ (Or.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [h'.one] using H _ (Or.inr ⟨T, rfl⟩)⟩

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma MeasureSubgroupEquivCondition.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : MeasureSubgroupEquivCondition S T) :
    MeasureSubgroupEquivCondition (push σ S) (push σ T) := by
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with e | ⟨⟨y0Impl⟩⟩
  · exact ⟨0, fun x => by simp [MulUnusedSectionVarsTheory.push, hA]⟩
  refine ⟨fun v s t => ∏ w, if σ w = v then A w (s w) (t w) else adjoinEqTop (t w = y0Impl), fun x => ?_⟩
  simp only [MulUnusedSectionVarsTheory.push, hA]
  refine Fintype.sum_of_injective (fun η v w => if σ w = v then η w else y0Impl)
    (fun a b e => funext fun w => by simpa using congrFun (congrFun e (σ w)) w) _ _
    (fun y hy => by_contra fun hc => hy ⟨fun w => y (σ w) w, funext fun v => funext fun w => ?_⟩)
    fun η => ?_
  · have := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul hc) v (mem_univ _)) w
      (mem_univ _)
    by_cases q : σ w = v
    · simp [q]
    · simp only [q, if_false] at this ⊢
      exact (by_contra fun e => this (value_eq_zero_convex_hull_perimeters e) : y v w = y0Impl).symm
  · rw [prod_comm]
    simp only [if_true]
    congr 1
    refine prod_congr rfl fun w _ => ?_
    rw [Fintype.prod_eq_single (σ w) fun v hvImpl => by simp [hvImpl.symm]]; simp

theorem SubmoduleAddSubmonoid.norm_le_bounded_continuous_function (h : SubmoduleAddSubmonoid φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : DerivationConstLinOrdCases K W → ℝ, SubmoduleAddSubmonoid φ' ∧
      (∀ T : DerivationConstLinOrdCases K V, φ T ≤ φ' (matrixSubIsClosedIInter fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨φ', h', H1, H2⟩ := h.ext' f (σ 0) (hσ 0)
    (fun S => (∏ ω ∈ range n, φ (matrixSubIsClosedIInter (push (σ ω) S.f))) ^ (n:ℝ)⁻¹)
    (by rw [prod_eq_one (f := fun ω => φ (matrixSubIsClosedIInter (push (σ ω) (1 : DerivationConstLinOrdCases K W).f))) fun ω _ =>
          le_antisymm (h.log_height_le_finrank_sub_is_closed_i_inter default fun _ => 1)
          (h.log_bound_is_closed_i_inter_prod_p_unit _ (fun _ _ => ()) one_ne_zero), Real.one_rpow])
    (fun S T => by
      rw [← Real.mul_rpow (prod_nonneg fun _ _ => h.value_nonneg_labelled_tensor _) (prod_nonneg fun _ _ => h.value_nonneg_labelled_tensor _),
        ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun ω _ => ?_
      rw [← h.mul']
      exact le_antisymm (h.intermediate_field_gt (S := push _ (kroneckerMapEqTrace S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.intermediate_field_gt (T := push _ (kroneckerMapEqTrace S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl))
    fun T S R => by
      rw [Real.le_rpow_inv_iff_of_pos (h.value_nonneg_labelled_tensor _) (prod_nonneg fun _ _ => h.value_nonneg_labelled_tensor _) n0,
        Real.rpow_natCast]
      refine le_trans (by simp) (prod_le_prod₀ (f := fun _ => φ T) (fun _ _ => h.value_nonneg_labelled_tensor _)
        fun ω _ => le_trans ?_ (h.finrank_bound (R.push (σ ω))))
      exact h.intermediate_field_gt (S := T.f) (fun _ s _ => s) fun x => by simp [push, up, hσ]
  have key : ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := fun a b => by
    have := H1 (matrixSubIsClosedIInter (aevalIdentity K Bool a b b)) (Real.rpow_pos_of_pos (prod_pos fun ω _ => one_pos.trans_le
      (h.log_bound_is_closed_i_inter_prod_p_unit _ (fun _ _ => true) (by simp [push, aevalIdentity]))) _)
    rw [Real.le_rpow_inv_iff_of_pos (h'.value_nonneg_labelled_tensor _) (prod_nonneg fun _ _ => h.value_nonneg_labelled_tensor _) n0,
      h'.matrix_eq_pow_sub_move, ← Real.rpow_mul two_pos.le, mul_comm] at this
    refine ind_all_in_proof (this.trans ?_)
    rw [Real.rpow_sum_of_pos two_pos]
    refine prod_le_prod₀ (fun _ _ => h.value_nonneg_labelled_tensor _) fun ω _ => ?_
    have := h.u_ne_finrank (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
      (fun (s : W → Bool) i => adjoinEqTop (s a = i)) fun s i => adjoinEqTop (i = s b)
    simp only [sum_eq_count_p, one_mul] at this
    exact le_trans (h.intermediate_field_gt (fun _ s => s) fun x => by simp [push, aevalIdentity]) this
  refine ⟨φ', h', H2, fun u v => le_antisymm (le_of_mul_le_mul_left ((key ..).trans ?_) n0)
    (ind_all_in_proof ?_), key⟩
  · simp [hσ]
  · rw [d, d, ← h.matrix_eq_pow_sub_move, ← h'.matrix_eq_pow_sub_move]; exact H2 (matrixSubIsClosedIInter (aevalIdentity K Bool u v v))

lemma SubmoduleAddSubmonoid.range_eq_add_push (h : SubmoduleAddSubmonoid φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have c : ∀ k ≤ n, ∑ ω ∈ range n, (if ω < k then (1:ℝ) else 0) = k := fun k hk => by
    rw [sum_boole, show (range n).filter (· < k) = range k by ext; simp; omega, card_range]
  rw [← c k (h1.trans h2), ← c k' h2, ← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp [h.value_eq_zero_algebra_map_identity]; omega

end MulUnusedSectionVarsTheory
