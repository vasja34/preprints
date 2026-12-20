-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.DistNonneg
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.DepthCondition
import ArithmeticFoundation.TensorValuations.LiouvilleFlats.IooHasDerivAtCondition
import ArithmeticFoundation.TensorValuations.LiouvilleFlats.DistBound

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

theorem MaxConditionLabelledTensor.finsupp_eq_add {O : MemConstMaxMaxData} (h : MaxConditionLabelledTensor O) : FlatConditionFlatAndLiouvilleCertificate O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.comap_submodule_identity_depth_condition hF
  refine ComputableIrreducibleCondition.not_forall_not_le (fun hno => hlt.not_ge ?_) hG
  simpa only [TensorValuation.comap_submodule_identity_tensor_valuation, G.or_comm_eq (i 2) (i 3)] using hno.dist_bound_tensor_valuation (i 0) (i 1) (i 2) (i 3)

noncomputable def euclideanSpaceSingle (l : Fin 2 × Bool) : EuclideanPlane :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem fin_cases_eq_liouville_flats (b : Bool) : euclideanSpaceSingle (0, b) = !₂[if b then 8 else -8, -3] := by
  ext i; fin_cases i <;> simp [euclideanSpaceSingle]

private theorem add_identity_euclidean_space_single (b : Bool) : euclideanSpaceSingle (1, b) = !₂[0, -3 + if b then 8 else -8] := by
  ext i; fin_cases i <;> simp [euclideanSpaceSingle]

private theorem injective_in_proof_euclidean_space_single : Function.Injective euclideanSpaceSingle := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    first | rfl | (exfalso; revert h0 h1; norm_num [euclideanSpaceSingle])

private theorem one_lt_norm_euclidean_space_single (l : Fin 2 × Bool) : 1 < ‖euclideanSpaceSingle l‖ := by
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (euclideanSpaceSingle l) 1)
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> norm_num [euclideanSpaceSingle]

private theorem dist_identity_euclidean_space_single (b c : Bool) : dist (euclideanSpaceSingle (1, b)) (euclideanSpaceSingle (0, c)) ^ 2 = 128 := by
  rw [fin_cases_eq_liouville_flats, add_identity_euclidean_space_single, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [Real.dist_eq]

private theorem fin_cases_eq_euclidean_space_single (i : Fin 3) : euclideanSpaceSingle (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
    (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) i := by
  ext j; fin_cases i <;> fin_cases j <;> norm_num [euclideanSpaceSingle]

private theorem norm_bound_in_proof_euclidean_space_single (l : Fin 2 × Bool) : ‖euclideanSpaceSingle l‖ ≤ 11 := by
  refine (norm_add_le ..).trans ?_
  have h := ComputableIrreducibleCondition.dist_le_add_dist_bound 0 (-3) 0 0
  rw [show (!₂[0, 0] : EuclideanPlane) = 0 by ext i; fin_cases i <;> simp, dist_zero_right] at h
  rw [PiLp.norm_single]
  split_ifs <;> norm_num at h ⊢ <;> linarith

private theorem pos_bound_euclidean_space_single {Λ Q : Type} (pos : Λ → EuclideanPlane) (e : Fin 2 × Bool → Λ) (he : ∀ l, pos (e l) = euclideanSpaceSingle l)
    (G : IccMaxData Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (hMvPolynomialEqMul : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.DistLeAdd O → F'.DistLeAdd O) ∧ F'.IsPositivelyHomogeneous ∧ ∀ (x : LabelledTensor Λ) (N : ℝ), x.SupportBoxLogCardLE N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : Function.Injective e := fun l l' h => injective_in_proof_euclidean_space_single (by rw [← he, ← he, h])
  have hCardBoundEuclideanSpaceSingle : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← dist_identity_euclidean_space_single b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.value_nonneg_comap_submodule ..) (hd _ _ fun i b' h => ?_) 2
    have h1 := congrArg Prod.fst (hinj (congrArg Prod.fst h))
    have h0 := congrArg Prod.fst (hinj (congrArg Prod.snd h))
    exact one_ne_zero (α := Fin 2) (h1.trans h0.symm)
  rw [Fin.sum_univ_two, G.or_comm_eq] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, hderImpl, valuationAlgebraMapConvexHullLeSum⟩ := ComputableIrreducibleCondition.mul_bound_in_proof_liouville_flats G _ _ _ _ hδ hδ1 (hCardBoundEuclideanSpaceSingle true false) (hCardBoundEuclideanSpaceSingle true true)
    (hCardBoundEuclideanSpaceSingle false false) (hCardBoundEuclideanSpaceSingle false true) hs
  obtain ⟨F', hF1Impl, hMapEuclideanSpaceSingle, hmapSpan⟩ := G.dist_nonneg_dist_nonneg _ _ _ r θ hr hθ hab hq hderImpl _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', hMapEuclideanSpaceSingle, hF1Impl, fun x N hN hx => ?_⟩
  choose l hl hl1Impl hlpImpl using fun v => ComputableIrreducibleCondition.dist_bound_choose _ (hx v)
  have h1 := hmapSpan { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hl v, hl1Impl v⟩) fun v => by
    refine (ComputableIrreducibleCondition.dist_le_mul_liouville_flats (R := 12) (hl v) (hl1Impl v) valuationAlgebraMapConvexHullLeSum (fun _ => G.value_nonneg_comap_submodule ..) (fun i => ?_) fun i => ?_).trans
      (by linarith)
    · rw [hlpImpl, ← fin_cases_eq_euclidean_space_single, dist_add_right, ← he]
      refine le_of_eq_of_le ?_ (hd _ _ fun j b h => ?_)
      · fin_cases i <;> rfl
      · exact (one_lt_norm_euclidean_space_single (j, b)).not_ge (by rw [← he, ← (Prod.mk.inj h).1]; exact hx v)
    · rw [hlpImpl, ← fin_cases_eq_euclidean_space_single, dist_add_right]
      exact (dist_le_norm_add_norm ..).trans ((add_le_add (hx v) (norm_bound_in_proof_euclidean_space_single _)).trans (by norm_num))
  rw [add_mul, ← add_assoc]
  refine le_trans (F'.log_bound_add_le_add (x := { x with y := _ }) hN (pos ∘ x.y) (by linarith) fun v => ?_)
    (add_le_add h1 le_rfl)
  rw [F'.d_eq_dist, ← dist_add_right _ _ !₂[0, 3], sub_add_cancel, Function.comp_apply, ← hlpImpl]
  exact ComputableIrreducibleCondition.dist_bound_liouville_flats (hl v) (hl1Impl v) valuationAlgebraMapConvexHullLeSum

theorem pos_bound (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlane) (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = euclideanSpaceSingle l) → ∀ (O : MemConstMaxMaxData) (G : TensorValuation Λ), G.DistLeAdd O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.DistLeAdd O ∧ F'.IsPositivelyHomogeneous ∧ ∀ (x : LabelledTensor Λ) (N : ℝ), x.SupportBoxLogCardLE N → (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, hδ, hδ1, hδ2, hLeEuclideanSpaceSingle⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨min (1 / 2) (min (κ / 34) ((κ / 2) ^ 2 / 816)), by positivity, min_le_left .., le_min_iff.1 (min_le_right ..)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.comap_submodule_identity_depth_condition hG
  simp only [TensorValuation.comap_submodule_identity_tensor_valuation] at hd hs
  obtain ⟨F', h1, h2, h3⟩ := pos_bound_euclidean_space_single pos e he G' ι hδ hδ1 (half_pos hκ).le (by linarith) hd hs
  refine ⟨F', h1 O hG', h2, fun x N hN hx => (h3 x N hN hx).trans (add_le_add le_rfl ?_)⟩
  obtain ⟨A, -, hA⟩ := hN
  exact mul_le_mul_of_nonneg_right (by linarith) ((sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA)

end ArithmeticProofFramework
