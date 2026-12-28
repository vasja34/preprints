-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.BoxStartData

@[expose] public section



open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (vleft)

theorem start_polynomial {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)]
    {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlane),
      G.val (labelledTensor T y) + c * vleft k - C * vleft k ^ 2 ≤ G.val (labelledTensor (subalgebraEquivPermRangeChainData T A) fun p => y p.1 + k p.2)) :
    PolynomialVleftCondition G T y c := by
  intro A _ _ _ k
  have start : G.val (labelledTensor (subalgebraEquivPermRangeChainData T A) fun p => y p.1) ≤ G.val (labelledTensor T y) := by
    rw [polynomial_eq_eval_identity_mul_action_elim_condition, polynomial_eq_eval_identity]
    exact polynomial_bound_imp_le G _ fun p => .inr ⟨p.1, rfl, le_rfl⟩
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → G.val (labelledTensor T y) + c * vleft k ≤
      G.val (labelledTensor (subalgebraEquivPermRangeChainData T A) fun p => y p.1 + k p.2) + τ * (C * vleft k ^ 2) := fun τ h0 h1 => by
    have conv := (G.polynomial_gt (subalgebraEquivPermRangeChainData T A)).2 (Set.mem_univ fun p => y p.1) (Set.mem_univ fun p => y p.1 + k p.2)
      (sub_nonneg.2 h1) h0.le (sub_add_cancel 1 τ)
    have e : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
        fun p => y p.1 + τ • k p.2 := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    have small := h A fun a => τ • k a
    rw [vleft_identity_euclidean_plane k h0.le] at small
    simp only [e, smul_eq_mul] at conv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left start (sub_nonneg.2 h1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < C * vleft k ^ 2 + 1 := by positivity
  refine (key (min 1 (ε / (C * vleft k ^ 2 + 1))) (lt_min one_pos (div_pos hε hpos)) (min_le_left ..)).trans ?_
  have h1 := (le_div_iff₀ hpos).1 (min_le_right 1 (ε / (C * vleft k ^ 2 + 1)))
  linarith [lt_min one_pos (div_pos hε hpos)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem polynomial_le_log_inl_inr_log (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ L)) ≤ (L - 1) * logEquivPermRangeChainData T (.inl true) + logEquivPermRangeChainData T (.inl false) + ioiLog T ξ +
      logEquivPermRangeChainData T (.inl false) * Y ^ 2 / 4 := by
  classical
  have move := G.move T (inlInrEquivPermRangeChainData ξ 1) (.inl true) !₂[0, L] {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have e : Function.update (inlInrEquivPermRangeChainData ξ 1) (.inl true) !₂[0, L] = inlInrEquivPermRangeChainData ξ L := by
    funext v
    rcases v with (_ | _) | e <;> simp [inlInrEquivPermRangeChainData]
  have hd : dist (inlInrEquivPermRangeChainData ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    simp [inlInrEquivPermRangeChainData, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hL)]
  rw [e, G.d_eq_dist, hd] at move
  have hinImpl := polynomial_le_log_polynomial_log_bound h G one_pos
  unfold logEquivPermRangeChainData at hinImpl ⊢
  linarith

private theorem polynomial_bound_inl_inr_log (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ L)) ≤
      η * G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ (L / 2))) + L / 2 * G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by positivity
  have conv := (G.polynomial_gt T).2 (Set.mem_univ (inlInrEquivPermRangeChainData ξ (L / 2))) (Set.mem_univ (inlInrEquivPermRangeChainData ξ (L + η)))
    (div_nonneg hη hs.le) (div_nonneg (half_pos hL).le hs.le) (by field_simp; ring)
  have e : (η / (L / 2 + η)) • inlInrEquivPermRangeChainData ξ (L / 2) + (L / 2 / (L / 2 + η)) • inlInrEquivPermRangeChainData ξ (L + η) =
      inlInrEquivPermRangeChainData ξ L := by
    ext ((_ | _) | e) i <;> fin_cases i <;> simp [inlInrEquivPermRangeChainData] <;> field_simp <;> ring
  simp only [e, smul_eq_mul] at conv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at conv
  linarith

section sum
variable (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (inlMaximalIdealIdentity : logEquivPermRangeChainData T (.inl false) ≤ logEquivPermRangeChainData T (.inl true) + δ) (hQ : ∀ s, logEquivPermRangeChainData T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * logEquivPermRangeChainData T (.inl true) + ioiLog T ξ - D ≤ G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ L)))
include h hL hQ hf

include inlMaximalIdealIdentity in
private theorem polynomial_bound_linarith {η : ℝ} (hη : 0 ≤ η) :
    G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ L)) + (logEquivPermRangeChainData T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ (L + η))) := by
  have hL0Impl : 0 < L := by linarith
  have mulMemOfReal : G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ (L / 2))) ≤
      G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ L)) - L / 2 * logEquivPermRangeChainData T (.inl true) + L * ((D + δ + Q / 4) / L) := by
    rw [mul_div_cancel₀ _ hL0Impl.ne']
    linarith [polynomial_le_log_inl_inr_log h G (L := L / 2) (by linarith), hQ false]
  refine le_of_mul_le_mul_left ?_ (half_pos hL0Impl)
  linarith [polynomial_bound_inl_inr_log (T := T) (ξ := ξ) G hL0Impl hη, mul_le_mul_of_nonneg_left mulMemOfReal hη]

private theorem log_bound_inl_inr_log (hAevalGtElim : 0 ≤ Q) : logEquivPermRangeChainData T (.inl true) - (D + Q / 8) / L ≤ logEquivPermRangeChainData T (.inl false) := by
  have hL0Impl : 0 < L := by linarith
  have h1 : logEquivPermRangeChainData T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 :=
    div_le_div₀ hAevalGtElim (hQ false) (by norm_num) (by linarith)
  rw [sub_le_comm, le_div_iff₀ hL0Impl]
  linarith [polynomial_le_log_polynomial_log_bound h G hL0Impl]

include inlMaximalIdealIdentity in
private theorem polynomial_bound_decidable_eq (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlane} {q : A}
    {ϖ : ℝ} (hk : BoxStartData k q ϖ) (hlowImpl : ∃ a, k a 1 = 0) :
    G.val (labelledTensor T (inlInrEquivPermRangeChainData ξ L)) + (logEquivPermRangeChainData T (.inl true) - 4 * (D + δ + Q) / L) * vleft k -
        logEquivPermRangeChainData T (.inl true) / L * vleft k ^ 2 ≤ G.val (labelledTensor (subalgebraEquivPermRangeChainData T A) fun p => inlInrEquivPermRangeChainData ξ L p.1 + k p.2) := by
  have hL0Impl : 0 < L := by linarith
  have hout := log_nonneg_pow_le_log T (.inl true)
  have hAevalGtElim : 0 ≤ Q := (mul_nonneg hout (sq_nonneg Y)).trans (hQ true)
  have hη := (hk.box q).2.2
  have hsplit := range_eq_vleft k
  have hupImpl := range_bound_exists_flat k q
  have hlowImpl : 0 ≤ rangeConvexHullPerimeters k := by simpa [hlowImpl.choose_spec] using range_bound_euclidean_plane k hlowImpl.choose
  have hV := vleft_nonneg k
  have hϖ : ϖ ≤ vleft k := by
    obtain ⟨a, ha⟩ := hk.left
    have h1 := PiLp.dist_apply_le (k q) (k a) 0
    rw [hk.right, ha, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hk.value_nonneg_labelled_tensor] at h1
    exact h1.trans (vleft_eq_range k ▸ dist_bound_exists_flat (Set.finite_range k).isBounded ⟨q, rfl⟩ ⟨a, rfl⟩)
  have e1 : (D + δ + Q / 4) / L * k q 1 ≤ (D + δ + Q / 4) / L * vleft k := by gcongr; linarith
  have e2 : (D + Q / 8) / L * rangeConvexHullPerimeters k ≤ (D + Q / 8) / L * vleft k := by gcongr; linarith
  have e3Impl : vleft k * (Y / L) ^ 2 * logEquivPermRangeChainData T (.inl true) ≤ Q / 2 / L * vleft k := by
    have : logEquivPermRangeChainData T (.inl true) * Y ^ 2 / L / L ≤ Q / 2 / L := by gcongr; exact hQ true
    calc _ = logEquivPermRangeChainData T (.inl true) * Y ^ 2 / L / L * vleft k := by ring
      _ ≤ _ := by gcongr
  have e4 : vleft k * (ϖ / L) * logEquivPermRangeChainData T (.inl true) ≤ logEquivPermRangeChainData T (.inl true) / L * vleft k ^ 2 :=
    calc _ ≤ vleft k * (vleft k / L) * logEquivPermRangeChainData T (.inl true) := by gcongr
      _ = _ := by ring
  have total : (2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L) * vleft k ≤ 4 * (D + δ + Q) / L * vleft k := by
    have : 2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L = (3 * D + 2 * δ + 9 * Q / 8) / L := by ring
    rw [this]
    gcongr
    linarith
  have hVleftEqRange : vleft k * logEquivPermRangeChainData T (.inl true) = (rangeEuclideanPlane k + rangeConvexHullPerimeters k) * logEquivPermRangeChainData T (.inl true) := by rw [hsplit]
  linarith [polynomial_bound_box_start_data h G hk hL0Impl, polynomial_bound_linarith h G hL inlMaximalIdealIdentity hQ hf hη,
    mul_le_mul_of_nonneg_left (log_bound_inl_inr_log h G hL hQ hf hAevalGtElim) hlowImpl]

include inlMaximalIdealIdentity in
theorem inl_inr_log (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    PolynomialVleftCondition G T (inlInrEquivPermRangeChainData ξ L) (logEquivPermRangeChainData T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine start_polynomial (C := logEquivPermRangeChainData T (.inl true) / L) (div_nonneg (log_nonneg_pow_le_log ..) (by linarith))
    fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨l, hl⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 1
  let c : EuclideanPlane := !₂[-k q 0, -k b 1]
  have hk : BoxStartData (fun a => k a + c) q (k q 0 - k l 0) :=
    ⟨fun a => by simp [c, hq a, hl a, hb a], ⟨l, by simp [c]; ring⟩, by simp [c]⟩
  have h1 := polynomial_bound_decidable_eq h G hL inlMaximalIdealIdentity hQ hf hD hδ hk ⟨b, by simp [c]⟩
  have h2 := G.eval_identity_flat_hg (labelledTensor (subalgebraEquivPermRangeChainData T A) fun p => inlInrEquivPermRangeChainData ξ L p.1 + k p.2) c
  simp only [vleft_identity_convex_hull_perimeters, ← add_assoc] at h1
  exact h1.trans h2.le

end sum

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
