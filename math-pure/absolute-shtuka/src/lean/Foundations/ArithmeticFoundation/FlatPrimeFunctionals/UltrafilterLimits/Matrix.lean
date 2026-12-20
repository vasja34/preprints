-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.FlatIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open NegMulLogDivAtTopTheory
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

private theorem FlatVleftIntegralUltrafilterData.e_nn_real_bound_matrix (Φ : FlatVleftIntegralUltrafilterData F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) : ∃ sh w, IsRowAllocation s.v sh w ∧ IsShiftSubgradient Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : Φ.q (s.withShifts β) = 0 :=
      tendsto_nhds_unique (Φ.tendsto_gt_ultrafilter (is_admissible_in_proof_algebra_map_identity hs β)) (by simp only [card_s_sup_eq_zero, tendsto_const_nhds])
    have hs0 : Φ.q s = 0 := h0 s.β
    exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, fun β => by simp [h0, hs0]⟩
  have h : ∀ᶠ p in ultrafilterInProof, ∃ x : ℕ × (MoveCarrier E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      PosTopCardEventuallyCurryIffData (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ MatrixSuppRowEventuallyCurryIffData s.v x.2.1 x.2.2 := by
    filter_upwards [filter_bound_algebra_map_identity (filter_in_proof_algebra_map_identity (I := I))] with p ⟨hL, hj⟩
    obtain ⟨n, τ, ht, -⟩ := log_bound_algebra_map_identity (Φ.Φ p) hs hj (L := p.1) (by linarith) 0
    obtain ⟨π, hπ⟩ := exists_ne_iff_zero_apply ht.ne
    exact ⟨(n, τ, π), ht, hπ⟩
  obtain ⟨x, hx⟩ := h.choice
  obtain ⟨w, hw, hsh, -⟩ := primes_le_padic_val_int F hs Φ.Φ Φ.le Φ.q (fun β => Φ.tendsto_gt_ultrafilter (is_admissible_in_proof_algebra_map_identity hs β)) hx
  exact ⟨_, w, hw, hsh⟩

private theorem is_admissible_in_proof_lim_valid {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex → Prop}
    {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.IsAdmissible Q) (hs' : s'.IsAdmissible Q) : (s.directSum s').IsAdmissible Q := by
  refine ⟨by rintro (i | i); exacts [hs.1 i, hs'.1 i], ?_⟩
  rintro (r | r)
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩

private theorem inl_eq_card {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {sh w} (h : IsRowAllocation (s.directSum s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 (r : ρ') (i : κ) : w (.inr r) (.inl i) = 0 := h.supp _ _ rfl
  have h2 (r : ρ) (i : κ') : w (.inl r) (.inr i) = 0 := h.supp _ _ rfl
  have h3 (r : ρ) : ∑ i, w (.inl r) (.inl i) = 1 := by simpa [h2] using h.row (.inl r)
  simp only [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  simp [h3]

private theorem FlatVleftIntegralUltrafilterData.card_le_add_matrix (Φ : FlatVleftIntegralUltrafilterData F I E) {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (c : ℝ)
    (hs : s.IsAdmissible (LocalImpl I E)) (hs' : s'.IsAdmissible (LocalImpl I E)) :
    Φ.q (s.directSum s') + Fintype.card ρ * c ≤ Φ.q ((s.withShifts fun i => s.β i + c).directSum s') := by
  obtain ⟨sh, w, hw, hsh⟩ := Φ.e_nn_real_bound_matrix (is_admissible_in_proof_lim_valid hs hs')
  refine le_of_eq_of_le ?_ (hsh (Sum.elim (fun i => s.β i + c) s'.β))
  simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, ← sum_mul, inl_eq_card hw]

theorem FlatVleftIntegralUltrafilterData.hs_le_antisymm (Φ : FlatVleftIntegralUltrafilterData F I E) : IsAdmissibleLocalConditionUltrafilterFlatDecidableEq I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' c hs hs'
  refine le_antisymm ?_ (Φ.card_le_add_matrix c hs hs')
  have h := Φ.card_le_add_matrix (-c) (is_admissible_in_proof_algebra_map_identity hs fun i => s.β i + c) hs'
  have e : ((s.withShifts fun i => s.β i + c).withShifts fun i => (s.withShifts fun i => s.β i + c).β i + -c) = s := by
    simp [FilteredColumnSystem.withShifts]
  rw [e] at h
  linarith

theorem FlatVleftIntegralUltrafilterData.diagonal_le_pow (Φ : FlatVleftIntegralUltrafilterData F I E) (Z : FlatMassMoveMoveData F) : IsAdmissibleLocalConditionColumnFunctional I E Φ.q (integratedColumnRank Z.F) := by
  intro ρ κ _ _ _ s hs
  refine le_of_tendsto_of_tendsto (Φ.tendsto_gt_ultrafilter hs) ((Z.link s I E hs).mono_left filter_bound_algebra_map_identity) ?_
  filter_upwards [filter_bound_algebra_map_identity (filter_in_proof_algebra_map_identity (I := I))] with p hp
  exact is_empty_or_nonempty_mul_le_mul_of_nonneg_le hs hp.2 _ (Φ.le p)

variable (C : LiouvilleFlatCertificate) {ℓ : ℕ} (hℓ : ℓ.Prime)

def flatVleft (E : Finset ℝ) (p : ℕ × ℕ) : GNonnegMonoGNonnegData (MoveCarrier E) :=
  if h : 0 < Flat.vleft (inlInrLocal E p.2 p.1) then C.vleftIdentityLeRfl hℓ _ h else polynomialGNonneg C.F.toTensorValuation (inlInrLocal E p.2 p.1)

theorem flat_vleft_eq_flat (p : ℕ × ℕ) : (flatVleft C hℓ E p).G = Flat.vleft (inlInrLocal E p.2 p.1) := by
  unfold flatVleft; split_ifs
  · rfl
  · exact C.F.vleft_identity _

theorem flat_vleft_eq_inl_inr (p : ℕ × ℕ) (S : Finset (MoveCarrier E)) :
    (flatVleft C hℓ E p).g S = C.F.g fun v : S => inlInrLocal E p.2 p.1 v := by
  unfold flatVleft; split_ifs <;> rfl

theorem flat_vleft_le_polynomial (p : ℕ × ℕ) {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (hT : Integral T)
    (h0 : T ≠ 0) : (flatVleft C hℓ E p).val T ≤ C.F.val (labelledTensor T (inlInrLocal E p.2 p.1)) := by
  unfold flatVleft; split_ifs with h
  · exact polynomial_bound_infimum_product_identity hℓ (C.F.vleft_identity _).le h (pow_dvd_ideal C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem flat_pos (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) : 0 < Flat.vleft (inlInrLocal E j L) := by
  have h1 : F.g ![(0 : EuclideanPlane), !₂[0, L]] ≤ F.g (inlInrLocal E j L) := F.is_empty_or_nonempty_zero_div_le <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  have h2 : 0 < dist (0 : EuclideanPlane) !₂[0, L] := dist_pos.2 fun h => hL.ne (by simpa using congrArg (· 1) h)
  exact (F.d_eq_dist _ _ ▸ h2).trans_le (h1.trans_eq (F.vleft_identity _))

private theorem flat_vleft_eq_flat_matrix (p : ℕ × ℕ) (hp : 0 < p.1) {X : MoveCarrier E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) : (flatVleft C hℓ E p).val T =
      sInfPolynomial C.F.toTensorValuation ℓ (Flat.vleft (inlInrLocal E p.2 p.1)) T (inlInrLocal E p.2 p.1) := by
  rw [flatVleft, dite_eq_left (flat_pos C.F p.2 (Nat.cast_pos.2 hp))]
  rfl

theorem flat_vleft_identity (p : ℕ × ℕ) (hp : 0 < p.1) {X : MoveCarrier E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (flatVleft C hℓ E p).val ((ℓ : ℚ) • T) = (flatVleft C hℓ E p).val T - 1 := by
  have h := flat_pos (E := E) C.F p.2 (L := p.1) (Nat.cast_pos.2 hp)
  rw [flat_vleft_eq_flat_matrix C hℓ p hp, flat_vleft_eq_flat_matrix C hℓ p hp]
  exact sub_identity_infimum_product_identity hℓ (C.F.vleft_identity _).le h (pow_dvd_ideal C hℓ _ le_rfl h) h0

private theorem polynomial_g_nonneg_le_card (Z : FlatMassMoveMoveData C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Nonempty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) {P : Finset ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (ψ : ℕ → ℕ × ℕ → GNonnegMonoGNonnegData (MoveCarrier E)) (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = flatVleft C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in filterFlatEvaluations, ∃ x : ℕ × (MoveCarrier E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      (PosTopCardEventuallyCurryIffData (polynomialGNonneg C.F.toTensorValuation (inlInrLocal E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧ MatrixSuppRowEventuallyCurryIffData s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInrLocal E p.2 p.1)) s I p.2 p.1 -
          cardSSup (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (logWeightPlusEntropy s.v (algebraMapIdentityPadicTensorValuations x.2.2 x.1) - negMulLogInProof (algebraMapIdentityPadicTensorValuations x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := flat_identity_ultrafilter_limits C hs (1 - integratedColumnRank Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [filter_in_proof_algebra_map_identity (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))]
    with p ⟨hL, hj⟩ hlowImpl
  obtain ⟨n, τ, π, ht, hπ, h⟩ := hK p.2 p.1 hj hL (by linarith)
  refine ⟨(n, τ, π), ⟨ht, hπ⟩, h P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  rw [hψ ℓ hℓ, flat_vleft_eq_flat_matrix C _ p (Nat.cast_pos.1 (zero_lt_two.trans_le hL))]

theorem filter_le_k (Z : FlatMassMoveMoveData C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ)
    (hs : s.IsAdmissible (LocalImpl I E)) : ∃ K : ℝ, ∀ᶠ p in filterFlatEvaluations, |cardSSup (flatVleft C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, by simp [card_s_sup_eq_zero]⟩
  obtain ⟨K, hK⟩ := polynomial_g_nonneg_le_card C Z hs (P := {ℓ}) (by simpa using hℓ) (fun _ => flatVleft C hℓ E)
    fun hMapAddSubmonoid h => by obtain rfl := mem_singleton.1 h; rfl
  have differentiableOnEqExp : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  set B : ℝ := Fintype.card ρ * ∑ r, ∑ i, (abs (Real.log |(s.v r i : ℝ)|) + 1) + |K|
  refine ⟨|integratedColumnRank Z.F s| + 1 + |B / Real.log ℓ|, ?_⟩
  filter_upwards [hK, filter_in_proof_algebra_map_identity (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)),
    (Z.link s I E hs).eventually (gt_mem_nhds (lt_add_one _))] with p ⟨x, ⟨ht, hπ⟩, h⟩ ⟨hL, hj⟩ hlowImpl hupImpl
  have h1 := is_empty_or_nonempty_mul_le_mul_of_nonneg_le (ψ := polynomialGNonneg C.F.toTensorValuation (inlInrLocal E p.2 p.1)) hs hj p.1 (flat_vleft_le_polynomial C hℓ p)
  have h2 := mul_le_mul_of_nonneg_left (hπ.unfold_supp ht.pos ht.ne).uniform_bounds_le_card (Nat.cast_nonneg (Fintype.card ρ))
  have h3 : K / p.1 ≤ |K| :=
    (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans (div_le_self (abs_nonneg K) (by linarith))
  rw [sum_singleton] at h
  have h4 := (le_div_iff₀' differentiableOnEqExp).2 (h.trans (add_le_add h2 h3))
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (B / Real.log ℓ), abs_nonneg (B / Real.log ℓ), le_abs_self (integratedColumnRank Z.F s),
      neg_abs_le (integratedColumnRank Z.F s)]

def flatVleftSingleIdentity (Z : FlatMassMoveMoveData C.F) (I : Finset BinaryIndex) (E : Finset ℝ) : FlatVleftIntegralUltrafilterData C.F I E where
  Φ := flatVleft C hℓ E
  singleIdentityUltrafilterFlat p _ := flat_vleft_eq_flat C hℓ p
  aevalIdentityIdentityUltrafilterFlat := flat_vleft_eq_inl_inr C hℓ
  le := flat_vleft_le_polynomial C hℓ
  bdd := filter_le_k C hℓ Z

open Classical in
def matrixUltrafilterLimits (Z : FlatMassMoveMoveData C.F) (I : Finset BinaryIndex) (E : Finset ℝ) (ℓ : ℕ) : ColumnFunctional BinaryIndex :=
  if h : ℓ.Prime then (flatVleftSingleIdentity C h Z I E).q else fun _ => 0

theorem matrix_identity_ultrafilter_limits (Z : FlatMassMoveMoveData C.F) : @matrixUltrafilterLimits C Z I E ℓ = @FlatVleftIntegralUltrafilterData.q _ _ _ (flatVleftSingleIdentity C hℓ Z I E) := by
  funext ρ κ s
  simp only [matrixUltrafilterLimits, hℓ, dite_true]

theorem matrix_in_proof_matrix (Z : FlatMassMoveMoveData C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    IsAdmissibleLocalConditionUltrafilterFlat I E (integratedColumnRank Z.F) P (matrixUltrafilterLimits C Z I E) := by
  classical
  intro ρ κ _ _ _ s hs ε hε
  set ψ : ℕ → ℕ × ℕ → GNonnegMonoGNonnegData (MoveCarrier E) := fun ℓ p =>
    if h : ℓ.Prime then flatVleft C h E p else polynomialGNonneg C.F.toTensorValuation (inlInrLocal E p.2 p.1)
  have hψ (ℓ : ℕ) (h : ℓ ∈ P) : ψ ℓ = flatVleft C (hP ℓ h) E := funext fun p => dite_eq_left (hP ℓ h)
  have hJImpl (β : κ → ℝ) := (Z.link _ I E (is_admissible_in_proof_algebra_map_identity hs β)).mono_left filter_bound_algebra_map_identity
  have hlim : Tendsto (fun p : ℕ × ℕ => ∑ ℓ ∈ P, Real.log ℓ *
      (cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInrLocal E p.2 p.1)) s I p.2 p.1 - cardSSup (ψ ℓ p) s I p.2 p.1)) ultrafilterInProof
      (𝓝 (∑ ℓ ∈ P, Real.log ℓ * (integratedColumnRank Z.F s - matrixUltrafilterLimits C Z I E ℓ s))) := by
    refine tendsto_finsetSum _ fun ℓ h => ((hJImpl s.β).sub ?_).const_mul _
    rw [hψ ℓ h, matrix_identity_ultrafilter_limits C (hP ℓ h)]
    exact (flatVleftSingleIdentity C (hP ℓ h) Z I E).tendsto_gt_ultrafilter hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : integratedColumnRank Z.F (s.withShifts β) = 0 :=
      tendsto_nhds_unique (hJImpl β) (by simp only [card_s_sup_eq_zero, tendsto_const_nhds])
    have hs0 : integratedColumnRank Z.F s = 0 := h0 s.β
    refine ⟨0, 0, fun β => by simp [h0, hs0], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [tendsto_nhds_unique hlim (b := 0) (by simp [card_s_sup_eq_zero])]
    simpa [logWeightPlusEntropy] using hε.le
  obtain ⟨K, hK⟩ := polynomial_g_nonneg_le_card C Z hs hP ψ hψ
  obtain ⟨x, hx⟩ := (hK.filter_mono filter_bound_algebra_map_identity).choice
  obtain ⟨w, hw, hsh, hLogNonnegTagCondition⟩ := primes_le_padic_val_int C.F hs (fun p => polynomialGNonneg C.F.toTensorValuation (inlInrLocal E p.2 p.1))
    (fun _ _ _ _ _ _ => le_rfl) (integratedColumnRank Z.F) hJImpl (hx.mono fun _ h => h.1)
  refine ⟨_, w, hsh, hw, ?_⟩
  have h := le_of_tendsto_of_tendsto hlim (hLogNonnegTagCondition.add (tendsto_gt_algebra_map_identity K)) (hx.mono fun _ h => h.2)
  linarith

end ArithmeticProofFramework.FlatRealization
