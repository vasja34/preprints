-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.AlgebraMapIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.NegMulLogDivAtTopTheory
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {s : FilteredColumnSystem BinaryIndex ρ κ}

theorem PosTopCardEventuallyCurryIffData.sum_bound_flat_identity [Nonempty ρ] {φ : GNonnegMonoGNonnegData (MoveCarrier E)} {j n : ℕ} {L K : ℝ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}
    (h : PosTopCardEventuallyCurryIffData φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ cardSSup φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ logCardAlgebraMapIdentity φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := exists_ne_iff_zero_apply h.ne
  have h1 := (hπ.unfold_supp h.pos h.ne).sum_bound_neg_mul_log s.β
  simp only [hπ.sum_identity_algebra_map_identity] at h1
  have hb : (1 : ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h3 : Fintype.card ρ * -|K| ≤
      Fintype.card ρ * (logCardAlgebraMapIdentity φ s I j L n τ + ∑ i, inlInrCard τ i / n * s.β i + 1 / L) := by
    nlinarith [h.top, le_abs_self K, abs_nonneg K]
  linarith [le_of_mul_le_mul_left h3 (by linarith)]

theorem log_bound_flat_identity (hs : s.IsAdmissible (LocalImpl I E)) : ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → moveCarrier s I E j n τ ≠ 0 → MatrixSuppRowEventuallyCurryIffData s.v τ π →
    logCardAlgebraMapIdentity (polynomialGNonneg F.toTensorValuation (inlInrLocal E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - negMulLogInProof (algebraMapIdentityPadicTensorValuations π n)) := by
  classical
  obtain ⟨K, hK⟩ := polynomial_distinct hs
  refine ⟨K, fun F j n L τ π hj hL hn h0 hπ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [logCardAlgebraMapIdentity, hπ.neg_mul_log_identity, sub_le_iff_le_add, div_le_iff₀' hn', polynomial_g_nonneg_eq_polynomial]
  linarith [hK F j n L τ hj hL hn h0]

theorem primes_le_padic_val_int [Nonempty ρ] (F : Flat) (hs : s.IsAdmissible (LocalImpl I E)) (Φ : ℕ × ℕ → GNonnegMonoGNonnegData (MoveCarrier E))
    (hΦ : ∀ p {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (labelledTensor T (inlInrLocal E p.2 p.1)))
    (J : ColumnFunctional BinaryIndex)
    (hJImpl : ∀ β, Tendsto (fun p => cardSSup (Φ p) (s.withShifts β) I p.2 p.1) ultrafilterInProof (𝓝 (J (s.withShifts β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → MoveCarrier E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in ultrafilterInProof, PosTopCardEventuallyCurryIffData (Φ p) s I p.2 p.1 (n p) (τ p) ∧ MatrixSuppRowEventuallyCurryIffData s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, IsRowAllocation s.v (fun i => ∑ r, w r i) w ∧ IsShiftSubgradient J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (logWeightPlusEntropy s.v (algebraMapIdentityPadicTensorValuations (π p) (n p)) - negMulLogInProof (algebraMapIdentityPadicTensorValuations (π p) (n p)))) ultrafilterInProof
        (𝓝 (logWeightPlusEntropy s.v w)) := by
  obtain ⟨K, hK⟩ := log_bound_flat_identity hs
  have hJs : Tendsto (fun p => cardSSup (Φ p) s I p.2 p.1) ultrafilterInProof (𝓝 (J s)) := hJImpl s.β
  obtain ⟨w, hw, hcol, hLogNonnegTagCondition⟩ := tendsto_gt_neg_mul_log (v := s.v) ultrafilterInProof (π := fun p => algebraMapIdentityPadicTensorValuations (π p) (n p))
    (tendsto_gt_filter.mono_left filter_bound_algebra_map_identity) (K := K + (|1 - J s| + ∑ i, |s.β i| + 1)) (by
      filter_upwards [h, filter_bound_algebra_map_identity (filter_in_proof_algebra_map_identity (I := I)),
        hJs.eventually (lt_mem_nhds (sub_one_lt (J s)))] with p ⟨ht, hπ⟩ ⟨hL, hj⟩ hlowImpl
      refine ⟨hπ.unfold_supp ht.pos ht.ne, ?_⟩
      have h1 := ht.sum_bound_flat_identity (K := 1 - J s) (by linarith) (by linarith)
      have h2 := hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ
      have h3 : logCardAlgebraMapIdentity (Φ p) s I p.2 p.1 (n p) (τ p) ≤
          logCardAlgebraMapIdentity (polynomialGNonneg F.toTensorValuation (inlInrLocal E p.2 p.1)) s I p.2 p.1 (n p) (τ p) := by
        classical
        have := hΦ p _ (integral_in_proof_algebra_map_identity _ (integral_in_proof_inl_inr_identity s p.2) (n p) (τ p)) ht.ne
        simp only [logCardAlgebraMapIdentity, polynomial_g_nonneg_eq_polynomial]
        gcongr
      linarith)
  refine ⟨w, hw, fun β => ?_, hLogNonnegTagCondition⟩
  have hlim := (hJs.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    ((tendsto_gt_algebra_map_identity 1).const_mul (Fintype.card ρ : ℝ))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (hJImpl β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  have h1 := card_bound_algebra_map_identity (Φ p) s p.1 ht.pos ht.ne β
  have h2 := ht.top
  simp only [hπ.sum_identity_algebra_map_identity, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  linarith

theorem flat_identity_ultrafilter_limits [Nonempty ρ] (C : LiouvilleFlatCertificate) (hs : s.IsAdmissible (LocalImpl I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L → -K₀ ≤ cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInrLocal E j L)) s I j L →
      ∃ n τ π, PosTopCardEventuallyCurryIffData (polynomialGNonneg C.F.toTensorValuation (inlInrLocal E j L)) s I j L n τ ∧ MatrixSuppRowEventuallyCurryIffData s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → GNonnegMonoGNonnegData (MoveCarrier E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (MoveCarrier E → Fin n → MoveCarrierLocal ρ κ I j) → ℚ,
            (ψ ℓ).val T = sInfPolynomial C.F.toTensorValuation ℓ (Flat.vleft (inlInrLocal E j L)) T (inlInrLocal E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInrLocal E j L)) s I j L - cardSSup (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (logWeightPlusEntropy s.v (algebraMapIdentityPadicTensorValuations π n) - negMulLogInProof (algebraMapIdentityPadicTensorValuations π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := inl_inr_identity_padic_tensor_valuations C hs
  set D := |K₀| + ∑ i, |s.β i| + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + K * (D + 1), fun j L hj hL hlowImpl => ?_⟩
  have hL0Impl : 0 < L := by linarith
  obtain ⟨n, τ, ht, differentiableOnEqExp⟩ := log_bound_algebra_map_identity (polynomialGNonneg C.F.toTensorValuation (inlInrLocal E j L)) hs hj hL0Impl K
  have hn : (0 : ℝ) < n := by exact_mod_cast ht.pos
  have nonnegativeLeMax := ht.sum_bound_flat_identity (by linarith) hlowImpl
  rw [logCardAlgebraMapIdentity, le_sub_iff_add_le, le_div_iff₀' hn, polynomial_g_nonneg_eq_polynomial] at nonnegativeLeMax
  obtain ⟨π, h1, h2, h3, hdefImpl⟩ := hK j n L (n * D) τ hj hL ht.pos (by positivity) ht.ne (by linarith)
  have hπ : MatrixSuppRowEventuallyCurryIffData s.v τ π := ⟨h1, h2, h3⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  set x := moveCarrier s I E j n τ
  have honeImpl (ℓ : ℕ) (hℓ : ℓ ∈ P) :
      cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInrLocal E j L)) s I j L - cardSSup (ψ ℓ) s I j L ≤ Fintype.card ρ *
        ((C.F.val (labelledTensor x (inlInrLocal E j L)) -
          sInfPolynomial C.F.toTensorValuation ℓ (Flat.vleft (inlInrLocal E j L)) x (inlInrLocal E j L)) / n + 1 / L) := by
    have a1 := ht.top
    have a2 : _ ≤ cardSSup (ψ ℓ) s I j L := card_bound_algebra_map_identity (ψ ℓ) s L ht.pos ht.ne s.β
    simp only [logCardAlgebraMapIdentity, polynomial_g_nonneg_eq_polynomial, hψ ℓ hℓ, sub_div] at a1 a2 ⊢
    linarith
  have hsum := (div_le_iff₀' hn).2 ((hdefImpl P hP).trans (le_of_le_of_eq (add_le_add_left (add_le_add_right differentiableOnEqExp _) _)
    (c := n * (logWeightPlusEntropy s.v (algebraMapIdentityPadicTensorValuations π n) - negMulLogInProof (algebraMapIdentityPadicTensorValuations π n) + (1 + K * (D + 1)) / L)) (by
      rw [hπ.neg_mul_log_identity]
      simp only [logWeightPlusEntropy, algebraMapIdentityPadicTensorValuations]
      ring)))
  refine (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (honeImpl ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans ?_
  simp only [mul_left_comm _ (Fintype.card ρ : ℝ), ← mul_sum, mul_add (Real.log _), sum_add_distrib, ← mul_div_assoc,
    ← sum_div, mul_one]
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [add_div _ (∑ ℓ ∈ P, _)]
  linarith

end ArithmeticProofFramework.FlatRealization.NegMulLogDivAtTopTheory
