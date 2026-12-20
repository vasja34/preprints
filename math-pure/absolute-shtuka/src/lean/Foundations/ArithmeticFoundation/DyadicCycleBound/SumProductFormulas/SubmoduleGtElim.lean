-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.MatrixSubmoduleAction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)

set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {l a cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankConditionVal k ↪ Fin (a + 1)) (cd : 𝓜.intermediateFieldFinInf → Fin cardFactorial → F)
variable {R X Λ C T matrixSubmoduleCenterInvariant U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype matrixSubmoduleCenterInvariant] [Fintype U] {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame}

lemma submodule_gt_none (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ) (g : Option (Option T) → F) :
    SubmoduleCard s fun κ (_ : Unit) => g (st v i κ) :=
  ((hst v i).sel_impl (hst v) (fun _ => none) fun u _ => g u).le hs fun _ => rfl

lemma submodule_gt_submodule_gt_elim (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) → Option Λ) (g : ((Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) → Option (Option (Option T)) → F) :
    SubmoduleCard s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  ((hopImpl v c).sel_impl (hst v) sl g).le hs fun _ => rfl

lemma submodule_gt_dec_card_condition (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool) (j : C ⊕ Λ) :
    SubmoduleCard s fun κ (_ : Unit) => adjoinEqTop (ArithmeticActionMatrixSubmodule (st · · κ) (op · · κ) v b j) := by
  rcases b with _ | _ <;> rcases j with c | i
  · exact submodule_gt_submodule_gt_elim hst hopImpl hs v c (fun _ => none) fun u _ => adjoinEqTop (u ≠ 1)
  · exact submodule_gt_none hst hs v i fun u => adjoinEqTop (u ≠ none)
  · exact submodule_gt_submodule_gt_elim hst hopImpl hs v c (fun _ => none) fun _ _ => adjoinEqTop ((none : Option T) ≠ none)
  · exact submodule_gt_none hst hs v i fun u => adjoinEqTop (u.join ≠ none)

lemma submodule_gt_elim_dec_card_condition (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (valuationBoundSubmoduleGtElim : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : CoeffConstantZeroCondition cardFactorial l (a + 1) J ⊕ U) :
    SubmoduleCard s fun κ (_ : Unit) => Sum.elim (cardFactorialOption e cd (st v · κ) (op v · κ) cl j) (valuationBoundSubmoduleGtElim (integrableOnGtNorm (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with (k | k | k) | k
  · exact submodule_gt_submodule_gt_elim hst hopImpl hs v c (fun _ => none) fun u _ => cardFactorialArithmeticAction e cd u k
  · exact submodule_gt_submodule_gt_elim hst hopImpl hs v c (fun _ => none) fun u _ => elimIdentityInjectiveArithmeticAction e cd u k
  · exact submodule_gt_submodule_gt_elim hst hopImpl hs v c (elimIdentityInjective e cd · k.1) fun u o => cl (if o = some none then none else elimIdentityInjective e cd u k.1) k.2
  · exact submodule_gt_submodule_gt_elim hst hopImpl hs v c (fun _ => none) fun _ _ => valuationBoundSubmoduleGtElim none k
  · exact submodule_gt_none hst hs v i fun _ => 0
  · exact submodule_gt_none hst hs v i fun _ => 0
  · exact submodule_gt_none hst hs v i fun _ => cl (some i) k.2
  · exact submodule_gt_none hst hs v i fun u => valuationBoundSubmoduleGtElim u.join k

lemma card_le_pow_submodule_gt_elim [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card matrixSubmoduleCenterInvariant * 2 ^ M ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (h6Impl : card S + card U ≤ q) :
    card ((Σ j, MatrixSubmoduleArithmeticAction matrixSubmoduleCenterInvariant J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (matrixSubmoduleCenterInvariant × ((LstCardFactorialArgsOps J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ LstCardFactorial J M × U)) * (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have hLeMulOfPosRightIdentity := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have c0 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
  have c1 : card matrixSubmoduleCenterInvariant * card (LstCardFactorialArgsOps J M) ≤ N * q ^ 1 := by
    rw [pow_one]
    refine le_trans ?_ (Nat.mul_le_mul h3 c0)
    rw [mul_assoc, mul_comm (2 ^ M), Fintype.card_sigma]
    exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2 ^ M) fun j _ => by simpa using sub_in_proof_enc_le_add_left (by omega)).trans
      (by simp))
  have c2 : card (LstCardFactorial J M) ≤ card (LstCardFactorialArgsOps J M) * q := by
    rw [Fintype.card_sigma]
    exact sum_le_card_nsmul _ _ _ fun p _ => by simpa using (sub_in_proof_enc_le_add_left (by omega)).trans (by omega : 2 ^ J ≤ q)
  have c3Impl : card matrixSubmoduleCenterInvariant * card (LstCardFactorial J M) ≤ N * q ^ (1 + 1) :=
    (Nat.mul_le_mul_left _ c2).trans (mul_assoc _ _ q ▸ mul_le_pow_power_estimates c1 (a_le_pow_sum_product_formulas le_rfl))
  have ofNatCond : card (Σ j, MatrixSubmoduleArithmeticAction matrixSubmoduleCenterInvariant J M j) ≤ N * q ^ 1 := by
    simpa [mul_sum] using c1
  have ofNatCondFinInf := le_refl (N * q ^ (10 * 100))
  have dvdRflAlg : 32 ≤ q ^ 5 := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_left Fact.out 5
  have dvdRflMk : 2 ≤ q := Fact.out
  simp only [Fintype.card_prod _ (_ ⊕ _), Fintype.card_prod (Sigma _), Fintype.card_prod Bool, mul_add (card matrixSubmoduleCenterInvariant),
    Fintype.card_sum, Fintype.card_prod (Fin _) S, ← mul_assoc (card matrixSubmoduleCenterInvariant), Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, ← pow_mul, show 16 * 2 ^ 1 = 32 from rfl]
  generalize 2 ^ J * γ + 1 = Z, card matrixSubmoduleCenterInvariant * card (LstCardFactorialArgsOps J M) = A, card matrixSubmoduleCenterInvariant * card (LstCardFactorial J M) = B,
    card (Σ j, MatrixSubmoduleArithmeticAction matrixSubmoduleCenterInvariant J M j) = D at *
  nb

lemma submodule_gt_elim_sum_product_formulas (hst : ∀ v i, DecCardCondition m (2 ^ m) (st v i)) (hopImpl : ∀ v c, DecCardCondition m (2 ^ m) (op v c)) (hJImpl : J = m + 1)
    (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F)) {valuationBoundSubmoduleGtElim : Option T → U → F}
    (hd : valuationBoundSubmoduleGtElim none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M) (h3 : card matrixSubmoduleCenterInvariant * 2 ^ M ≤ N) (h4 : card X ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (h6Impl : card (CoeffConstantZeroCondition cardFactorial l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (h8Impl : 10 ^ 5 ≤ q)
    (h9Impl : 2 * N ≤ 2 ^ σ) (h10Impl : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    SubmoduleCard (N * q ^ 1020) fun κ (y : matrixSubmoduleCenterInvariant × (Lst J M γ cardFactorial l (a + 1) ⊕ LstCardFactorial J M × U)) =>
      y.2.elim (elimCanonicalHeights e cd γ (st · · κ) (op · · κ) cl y.1) fun z => valuationBoundSubmoduleGtElim (bindCanonicalHeights γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have isPrimeSubmoduleGtElim : 2 ^ J = 2 ^ m * 2 := by rw [hJImpl, pow_succ]
  have hMulEqZeroIdentity : q ≤ q ^ 10 := Nat.le_self_pow (by omega) _
  have : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have hLeMulOfPosRightIdentity := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have hZImpl : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have := Nat.lt_two_pow_self (n := m)
    generalize 2 ^ m = Z at *
    exact le_trans (by pb) (pow_bound_in_proof_inst_fintype_priority (by omega))
  have hEquivFinIff := submodule_gt_equiv_fin (J := J) (γ := γ) (N := N) (q := q ^ 10) (σ := σ) (fun κ => ArithmeticActionMatrixSubmodule (st · · κ) (op · · κ))
    (fun κ v j => Sum.elim (cardFactorialOption e cd (st v · κ) (op v · κ) cl j) (valuationBoundSubmoduleGtElim (integrableOnGtNorm (st v · κ) j)))
    (submodule_gt_dec_card_condition hst hopImpl hZImpl) (submodule_gt_elim_dec_card_condition e cd hst hopImpl hZImpl cl valuationBoundSubmoduleGtElim) (MatrixSubmoduleArithmeticAction matrixSubmoduleCenterInvariant J M) hγ (by simp; omega)
    (fun j => (Nat.le_mul_of_pos_right _ (by positivity)).trans ((card_identity_matrix_submodule_action hM j).trans_le h3)) h4
    (by omega) (by rw [Fintype.card_sum]; omega) (by omega) (by omega) h9Impl h10Impl
  refine (hEquivFinIff.comp (SubmoduleCard.submodule_card_power_estimates fun y => SubmoduleCard.submodule_gt_power_estimates (fun _ : Unit => y.2.elim
    (fun z => (⟨z.1.1, y.1, z.1.2⟩, z.2.1, z.2.2.1, .inl z.2.2.2))
    fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)) fun x => x ())).le
    (card_le_pow_submodule_gt_elim hγ h3 h5 h6Impl) fun κ => ?_
  ext ⟨j, z | ⟨z, k⟩⟩
  · simp only [elimCanonicalHeights, equivFinMatrixSubmodule, Sum.elim_inl]
    cases equivFinIsomorphic γ (ArithmeticActionMatrixSubmodule (st · · κ) (op · · κ)) (MatrixSubmoduleArithmeticAction matrixSubmoduleCenterInvariant J M) _
    · rfl
    · simp only [Option.elim_some]
      cases canonicalHeightsPowerEstimates (J := C ⊕ Λ) _ _ <;> rfl
  · simp only [bindCanonicalHeights, equivFinMatrixSubmodule, Sum.elim_inr, of_nat_eq_s hγ _ true]
    cases equivFinIsomorphic γ (ArithmeticActionMatrixSubmodule (st · · κ) (op · · κ)) (MatrixSubmoduleArithmeticAction matrixSubmoduleCenterInvariant J M) _
    · exact congrFun hd k
    · simp only [Option.elim_some, Option.bind_some]
      cases canonicalHeightsPowerEstimates (J := C ⊕ Λ) _ _
      · exact congrFun hd k
      · rfl

end
end ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
