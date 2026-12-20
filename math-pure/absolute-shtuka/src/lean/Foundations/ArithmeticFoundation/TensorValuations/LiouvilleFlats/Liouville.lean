-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.LiouvilleCondition
public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.LenIntegral

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → EuclideanPlane} {e : WeierstrassCurveSubmodule → Λ}

open Classical in
noncomputable def liouvilleLiouvilleFlats (e : WeierstrassCurveSubmodule → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ LiouvilleCondition e z.1 z.2}

theorem liouville_iff {p q : Λ} : (p, q) ∈ liouvilleLiouvilleFlats e ↔ p ≠ q ∧ LiouvilleCondition e p q := by simp [liouvilleLiouvilleFlats]

theorem injective_pos (he : ∀ l, pos (e l) = euclideanSpaceSingle l) : (liouvilleLiouvilleFlats e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), liouville_iff.2 ⟨fun h => ?_, injective_zero_ne_one he _ _⟩⟩
  simpa using injective_in_proof_euclidean_space_single ((he _).symm.trans ((congrArg pos h).trans (he _)))

theorem push_cut_and_interior_coordinates (he : ∀ l, pos (e l) = euclideanSpaceSingle l) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p) → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (evalEqNatDegree : ∀ f : TensorValuation Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ liouvilleLiouvilleFlats e, f.d z.1 z.2 ≤ s * dist (pos z.1) (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (labelledTensor (ℓ i) id) + ρ i * s ≤ f.val (labelledTensor b id))
    (h : ∀ f : TensorValuation Λ, f.MemUnivCondition → (∀ p q, LiouvilleCondition e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (labelledTensor (ℓ i) id) + ρ i ≤ f.val (labelledTensor b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (labelledTensor x id) + f.val (labelledTensor b id)) :
    MemExpCondition MemConstMaxMaxData.memUniv (push e (cutAndInteriorCoordinates Q)) (tensorKroneckerProduct x b) := by
  have : Nonempty Λ := ⟨e (0, true)⟩
  refine MemExpCondition.exp_bound_order_dual_integral (hx.1.kronecker_map_eq_trace hb.1) (value_ne_zero_of_isomorphic hx.2 hb.2) fun f hf => ?_
  rw [f.push', f.mul _ _ _ hx.2 hb.2]
  refine (polynomial_le_log_liouville_condition f e Q).trans ?_
  obtain ⟨s, hs, hd, hvalImpl⟩ := evalEqNatDegree f
  have hd' : ∀ p q, LiouvilleCondition e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    by_cases hp : p = q
    · rw [hp, f.value_eq_zero_algebra_map_identity, dist_self, mul_zero]
    · exact hd (p, q) (liouville_iff.2 ⟨hp, hpq⟩)
  rcases hs.eq_or_lt with rfl | hs
  · have h1 := mul_le_mul_of_nonneg_right (sum_le_mul_liouville_condition he f le_rfl hd') (Real.log_natCast_nonneg (Fintype.card Q))
    linarith [f.value_nonneg_labelled_tensor (labelledTensor x id), f.value_nonneg_labelled_tensor (labelledTensor b id)]
  have h1 := h (f.evalIff s⁻¹ (inv_nonneg.2 hs.le)) (TensorValuation.DistLeAdd.eval_iff hf _ _)
    (fun p q hpq => by rw [TensorValuation.eval_iff_eq_mul, inv_mul_le_iff₀ hs]; exact hd' p q hpq) fun i hi => by
      rw [TensorValuation.eval_iff_eq_mul_comap_submodule, TensorValuation.eval_iff_eq_mul_comap_submodule, le_inv_mul_iff₀ hs]
      refine le_trans (le_of_eq ?_) (hvalImpl i hi)
      field_simp
  simp only [TensorValuation.eval_iff_eq_mul_comap_submodule, TensorValuation.eval_iff_eq_mul, ← mul_sum, ← mul_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hs)

end

theorem log_bound_liouville {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 := by
  have h1 := Real.one_lt_exp_iff.2 hy
  have h2 := Nat.le_ceil (Real.exp y)
  refine ⟨⌈Real.exp y⌉₊, Nat.one_lt_cast.1 (h1.trans_le h2), (Real.le_log_iff_exp_le (by linarith)).2 h2,
    (Real.log_le_iff_le_exp (by linarith)).2 ((Nat.ceil_lt_add_one (by linarith)).le.trans ?_)⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1]

theorem exp_bound_liouville {ι : Type} [Fintype ι] (l : ι → LabelledTensor EuclideanPlane) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).logCardLabelledTensor) ≤ δ := by
  have h0 : ∀ i, 0 ≤ (l i).logCardLabelledTensor := fun i => (l i).univ_mem_univ.value_nonneg_labelled_tensor
  have hS : 0 ≤ ∑ i, (l i).logCardLabelledTensor := sum_nonneg fun i _ => h0 i
  refine ⟨min (κ / 4) (δ / (4 * (∑ i, (l i).logCardLabelledTensor + 1))), by positivity,
    (le_div_iff₀' four_pos).1 (min_le_left ..), fun i => ?_⟩
  have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (κ / 4) (δ / (4 * (∑ i, (l i).logCardLabelledTensor + 1))))
  have h2 : 0 ≤ min (κ / 4) (δ / (4 * (∑ i, (l i).logCardLabelledTensor + 1))) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => h0 i) (mem_univ i)) h2
  linarith

theorem integral_bound_liouville (F : Flat) (hF : F.MemUnivCondition) (hF' : F.IsPositivelyHomogeneous) {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : ι → LabelledTensor EuclideanPlane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : WeierstrassCurveSubmodule → Λ) (π : EuclideanPlane → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = euclideanSpaceSingle l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : LabelledTensor EuclideanPlane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCardLabelledTensor ≤ N →
        (∀ G : Flat, G.MemUnivCondition → G.IsPositivelyHomogeneous → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          MemExpCondition MemConstMaxMaxData.memUniv (push e (cutAndInteriorCoordinates (Fin w))) (tensorKroneckerProduct (tensorPower ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (labelledTensor b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', hInfinitePlaceEqLeMaxLeft, sideLiouville⟩ := exp_bound_liouville l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := dist_bound_liouville_condition F l hl hκ' sideLiouville
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := dist_le_pos hκ'
  have : Nonempty Λ := ⟨e (0, true)⟩
  choose q hq hint using fun i => c_ne_nat_abs (l i).T
  have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hq i).ne'
  set ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ := fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T)
  have hℓ : ∀ (f : TensorValuation Λ) i, f.val (labelledTensor (ℓ i) id) = f.val (labelledTensor (l i).T (π ∘ (l i).y)) := fun f i =>
    (f.push' _ _ _).trans (f.smul (hq' i) _ _)
  have hPowIdentityLiouville : ℓ i₀ ≠ 0 := push_ne_zero (smul_ne_zero (hq' i₀) h₀) _
  have hPolynomialIdentityLiouville : ∀ f : TensorValuation Λ, f.val (labelledTensor (ℓ i₀) id) = 0 := fun f =>
    (hℓ f i₀).trans (f.const _ _ fun u v => by rw [Subsingleton.elim u v])
  obtain ⟨c, hc, hcat⟩ := polynomial_bound_len_integral (A := fun i _ => ∀ v, (l i).X v) (E := liouvilleLiouvilleFlats e)
    (len := fun z => dist (pos z.1) (pos z.2)) (ℓ := ℓ) (F.comapSubmodule pos) (injective_pos he)
    (fun z hz => dist_pos.2 (hpos.ne (liouville_iff.1 hz).1)) (fun z _ => by rw [TensorValuation.comap_submodule_identity_tensor_valuation, F.d_eq_dist])
    (fun i => (hint i).push _) hPowIdentityLiouville
  obtain ⟨ϱ, hLamBoundBound⟩ := exists_nat_gt (2 * c / κ)
  have hValueNonnegLiouville : (0 : ℝ) < ϱ := lt_of_le_of_lt (by positivity) hLamBoundBound
  rw [div_lt_iff₀ hκ] at hLamBoundBound
  set M := ∑ i, (F.comapSubmodule pos).val (labelledTensor (ℓ i) id)
  have hM : ∀ i, (F.comapSubmodule pos).val (labelledTensor (ℓ i) id) ≤ M := fun i =>
    single_le_sum (f := fun i => (F.comapSubmodule pos).val (labelledTensor (ℓ i) id)) (fun i _ => TensorValuation.value_nonneg_labelled_tensor _ _) (mem_univ i)
  have hM0Impl : 0 ≤ M := (TensorValuation.value_nonneg_labelled_tensor _ _).trans (hM i₀)
  set α := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 < α := by positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have ht0Impl : 0 < t := by positivity
  have hB₁ : (0 : ℝ) ≤ ϱ * Fintype.card Λ := by positivity
  have hB₂ : 0 ≤ c * (32 * (t + 1) + α + 1) := by positivity
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1),
    he, fun p hp => (hπ p hp).1.trans (by linarith), Nat.cast_pos.1 hValueNonnegLiouville, by linarith,
    fun x N v hx hx0 hy hN hxNImpl hvImpl => ?_⟩
  have inlInr : 0 < N := by linarith
  obtain ⟨w, hw, hw₁, hw₂⟩ := log_bound_liouville (mul_pos ht0Impl inlInr)
  have hMulEqMulLeMulOfNonnegLeftLiouville : 0 ≤ 2 * κ' * N := by positivity
  have hNMembership : v ≤ N := by
    have := F.mul_bound_in_proof_comap_submodule (x.univ_mem_univ.mono hxNImpl) 0 zero_le_one fun u => by simpa [F.d_eq_dist] using hy u
    linarith [hvImpl F hF hF' fun i => by linarith]
  obtain ⟨u, hu0, huv, isUnitSubmoduleSubfield, hu⟩ : ∃ u, 0 ≤ u ∧ v - 2 * κ' * N ≤ u ∧ u ≤ N ∧
      ∀ r, 0 ≤ r → v - 2 * κ' * N ≤ r → u ≤ r :=
    ⟨max 0 (v - 2 * κ' * N), le_max_left .., le_max_right .., max_le inlInr.le (by linarith), fun _ => max_le⟩
  have hMulEqGcongr : ϱ * u ≤ ϱ * N := by gcongr
  have hMulIdentityLiouville : 0 ≤ ϱ * u := by positivity
  set a := ⌈4 * ϱ / δ * N⌉₊
  have ha₁ : ϱ * N ≤ a * (δ / 4) := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * ϱ / δ * N)) (by positivity : 0 ≤ δ / 4)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have ha₂ : a ≤ α * N := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [hα]; linarith)
  have hLogEqByLiouville : ϱ * N ≤ γ * Real.log w := by
    have h1 : ϱ / γ * N ≤ t * N := by gcongr; rw [ht]; linarith [mul_nonneg hα0.le hM0Impl]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hw₁) hγ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at h2
  have hΓ : ∀ i, a * (F.comapSubmodule pos).val (labelledTensor (ℓ i) id) ≤ 32 * Real.log w - ϱ * u := fun i => by
    have h1 := mul_le_mul ha₂ (hM i) (TensorValuation.value_nonneg_labelled_tensor _ _) (by positivity)
    have h2 : 0 ≤ ϱ / γ * N := by positivity
    have h3 := Real.log_natCast_nonneg w
    rw [ht] at hw₁
    linarith
  obtain ⟨Y, _, b, hb, hb0Impl, hY, hbz, modelLiouville, evalEqNatDegree⟩ := hcat a _ hΓ
  have hsize : c * (32 * Real.log w - ϱ * u + a + 1) ≤
      (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have h1 : c * (32 * Real.log w - ϱ * u + a + 1) ≤ c * ((32 * (t + 1) + α + 1) * N) := by
      gcongr
      linarith
    have h2 : 0 ≤ (ϱ * Fintype.card Λ + (t + 1)) * N := by positivity
    linarith
  refine ⟨w, Y, inferInstance, b, hw, hb, ?_, hY.trans hsize, fun z => (hbz z).trans (Real.exp_le_exp.2 hsize),
    ?_, ?_⟩
  · have : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
    refine push_cut_and_interior_coordinates he _ ⟨(hx.push _).finrank_eq_submodule _, value_ne_zero_node_gt_add (push_ne_zero hx0 _) _⟩ ⟨hb, hb0Impl⟩ ℓ a _ evalEqNatDegree
      fun f hf hd hfb => ?_
    have hx' : 0 ≤ f.val (labelledTensor x.T (π ∘ x.y)) := f.value_nonneg_labelled_tensor _
    have hPolynomialIdentityLiouvilleFlats : 0 ≤ ϱ * f.val (labelledTensor x.T (π ∘ x.y)) := by positivity
    have differentiableOnEqExp := Real.log_natCast_nonneg w
    have hMulLeMulOfNonnegRightIdentityLiouville := mul_le_mul_of_nonneg_right (sum_le_mul_liouville_condition (s := 1) he f zero_le_one (by simpa using hd)) differentiableOnEqExp
    have hgauge := hfb i₀ hPowIdentityLiouville
    rw [hPolynomialIdentityLiouville, hPolynomialIdentityLiouville] at hgauge
    rw [f.pow, f.push', Fintype.card_fin, Function.id_comp]
    rcases hcases Λ pos e π he hπ x N v hy hxNImpl hvImpl f hf hd with h | ⟨i, h⟩ | h
    ·
      linarith [mul_le_mul_of_nonneg_right h differentiableOnEqExp]
    ·
      have h' : (F.comapSubmodule pos).val (labelledTensor (ℓ i) id) + δ / 4 ≤ f.val (labelledTensor (ℓ i) id) := by rwa [hℓ, hℓ]
      have hi : ℓ i ≠ 0 := fun h0 => by
        rw [h0, f.zero, TensorValuation.zero] at h'
        linarith
      linarith [hfb i hi, mul_le_mul_of_nonneg_left h' a.cast_nonneg]
    ·
      linarith [mul_le_mul_of_nonneg_left (hu _ hx' h) hValueNonnegLiouville.le]
  · have : 0 ≤ (ϱ * Fintype.card Λ + c * (32 * (t + 1) + α + 1)) * N := by positivity
    linarith
  · have h1 : ϱ * κ ≤ ϱ * κ * N := le_mul_of_one_le_right (by positivity) hN
    have h2 := mul_le_mul_of_nonneg_left huv hValueNonnegLiouville.le
    have h3 := mul_le_mul_of_nonneg_left hInfinitePlaceEqLeMaxLeft (by positivity : 0 ≤ ϱ * N)
    have h4 : F.val (labelledTensor b pos) ≤ 32 * Real.log w - ϱ * u + c := modelLiouville
    linarith

end Liouville

end ArithmeticProofFramework
