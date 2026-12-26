-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.PowerEstimates

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)

set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {R X ValuationSubringValuationCondition V : Type} [Fintype X] [Fintype ValuationSubringValuationCondition] [Fintype V] {J γ : ℕ}

lemma canonical_heights_iff_isomorphic {S : ValuationSubringValuationCondition → Prop} {n : ℕ} (h : dist_bound_power_estimates S ≤ n) (j : ValuationSubringValuationCondition) : S j ↔ ∃ s : Fin n, canonicalHeightsPowerEstimates S s = some j :=
  ⟨fun a => ⟨⟨_, (card_lt_card_equiv_fin_lt a).trans_le h⟩, canonical_heights_iff.2 ⟨a, rfl⟩⟩, fun ⟨_, a⟩ => (canonical_heights_iff.1 a).1⟩

lemma i_identity {S : ValuationSubringValuationCondition → Prop} {i i' : ℕ} {j : ValuationSubringValuationCondition} (h : canonicalHeightsPowerEstimates S i = some j) (h' : canonicalHeightsPowerEstimates S i' = some j) : i = i' :=
  (canonical_heights_iff.1 h).2.symm.trans (canonical_heights_iff.1 h').2

def MatrixPosCardBitsData (γ : ℕ) (ac : Bool → ValuationSubringValuationCondition → Prop) (j : ℕ) : Prop := ∀ b, dist_bound_power_estimates (ac b) ≤ 2 ^ j * cond b 1 γ
def MvPolynomialSubringCondition (γ : ℕ) (ac : X → Bool → ValuationSubringValuationCondition → Prop) (j : ℕ) (v : X) : Prop :=
  MatrixPosCardBitsData γ (ac v) j ∧ (j = 0 ∨ ¬ MatrixPosCardBitsData γ (ac v) (j - 1))
def equivFinIsomorphic (γ : ℕ) (ac : X → Bool → ValuationSubringValuationCondition → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (p : Σ j, Pl j) :
    Option X := canonicalHeightsPowerEstimates (MvPolynomialSubringCondition γ ac p.1) (Fintype.equivFin _ p.2)

lemma MatrixPosCardBitsData.mono {ac : Bool → ValuationSubringValuationCondition → Prop} {i j : ℕ} (H : MatrixPosCardBitsData γ ac i) (h : i ≤ j) : MatrixPosCardBitsData γ ac j := fun b =>
  (H b).trans (Nat.mul_le_mul_right _ (sub_in_proof_enc_le_add_left h))

variable {ac : X → Bool → ValuationSubringValuationCondition → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma MvPolynomialSubringCondition.isomorphic_impl {i j : ℕ} {v : X} (hi : MvPolynomialSubringCondition γ ac i v) (hj : MvPolynomialSubringCondition γ ac j v) : i = j := by
  have k : ∀ i j, MvPolynomialSubringCondition γ ac i v → MvPolynomialSubringCondition γ ac j v → j ≤ i := fun i j a b => not_lt.1 fun l =>
    b.2.resolve_left (by omega) (a.1.mono (by omega))
  exact (k _ _ hj hi).antisymm (k _ _ hi hj)

lemma exists_card_le_univ_le_mul_of_pos_right (hγ : 1 ≤ γ) (h1 : card ValuationSubringValuationCondition ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), MvPolynomialSubringCondition γ ac j v := by
  have e : MatrixPosCardBitsData γ (ac v) J := fun b => ((card_le_univ _).trans h1).trans
    (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega))
  exact ⟨⟨Nat.find ⟨J, e⟩, Nat.lt_succ_of_le (Nat.find_min' _ e)⟩, Nat.find_spec ⟨J, e⟩,
    (Nat.eq_zero_or_pos _).imp id fun h => Nat.find_min ⟨J, e⟩ (Nat.sub_lt h one_pos)⟩

lemma MvPolynomialSubringCondition.log_bound {j : ℕ} {v : X} (h : MvPolynomialSubringCondition γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + dist_bound_power_estimates (ac v true)) + dist_bound_power_estimates (ac v false)) := by
  rcases j with _ | j
  · rw [mul_add γ]; omega
  obtain ⟨b, hb⟩ := not_forall.1 (h.2.resolve_left (by omega))
  cases b <;> simp [pow_succ] at hb ⊢ <;> nlinarith [Nat.zero_le (γ * dist_bound_power_estimates (ac v true))]

lemma dist_bound_bound_isomorphic (j : ℕ) :
    dist_bound_power_estimates (MvPolynomialSubringCondition γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + dist_bound_power_estimates (ac v true)) + dist_bound_power_estimates (ac v false)) := by
  rw [dist_bound_power_estimates, card_filter, sum_mul, mul_sum]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hu
  · simpa using hu.log_bound
  · simp

lemma dist_bound_le_cond {p : Σ j, Pl j} {v : X} (h : equivFinIsomorphic γ ac Pl p = some v) (b : Bool) :
    dist_bound_power_estimates (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := (canonical_heights_iff.1 h).1.1 b

lemma equiv_fin_identity_isomorphic (hγ : 1 ≤ γ) (h1 : card ValuationSubringValuationCondition ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + dist_bound_power_estimates (ac v true)) + dist_bound_power_estimates (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ)) (v : X) :
    ∃! p, equivFinIsomorphic γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := exists_card_le_univ_le_mul_of_pos_right (ac := ac) hγ h1 v
  have hcap : dist_bound_power_estimates (MvPolynomialSubringCondition γ ac j) ≤ card (Pl j) :=
    Nat.le_of_mul_le_mul_right ((dist_bound_bound_isomorphic j).trans (h3 j)) (by positivity)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (card_lt_card_equiv_fin_lt hj).trans_le hcap⟩⟩, canonical_heights_iff.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨i, p⟩ h
  obtain ⟨hi, hp⟩ := canonical_heights_iff.1 h
  obtain rfl : i = j := Fin.ext (hi.isomorphic_impl hj)
  exact congrArg _ ((Equiv.eq_symm_apply _).2 (Fin.ext hp.symm))

lemma submodule_gt_equiv_fin {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → ValuationSubringValuationCondition → Prop) (polynomialMvPolynomialElimCenterInvariant : (R → F) → X → ValuationSubringValuationCondition → V → F)
    (ha : ∀ v b j, SubmoduleCard q fun κ (_ : Unit) => adjoinEqTop (ac κ v b j)) (hvImpl : ∀ v j k, SubmoduleCard q fun κ (_ : Unit) => polynomialMvPolynomialElimCenterInvariant κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card ValuationSubringValuationCondition ≤ 2 ^ J) (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (h6Impl : card V ≤ q) (h7 : σ ≤ q) (h8Impl : 10 ^ 5 ≤ q)
    (h9Impl : 2 * N ≤ 2 ^ σ) (h10Impl : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    SubmoduleCard (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (equivFinIsomorphic γ (ac κ) Pl y.1).elim 0 fun v => (canonicalHeightsPowerEstimates (ac κ v y.2.1) y.2.2.1).elim 0 (polynomialMvPolynomialElimCenterInvariant κ v) y.2.2.2 := by
  have hc : ∀ j ≤ J, ∀ b, 2 ^ j * cond b 1 γ < 2 ^ J * γ + 1 := fun j hj b =>
    Nat.lt_succ_of_le (Nat.mul_le_mul (sub_in_proof_enc_le_add_left hj) (by cases b <;> simp [hγ]))
  have hJImpl := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have g1 := SubmoduleCard.submodule_card_power_estimates (s := q) (g := fun κ (y : X × ValuationSubringValuationCondition × (Bool ⊕ Option V)) => y.2.2.elim
    (fun b => adjoinEqTop (ac κ y.1 b y.2.1)) fun o => o.elim 1 (polynomialMvPolynomialElimCenterInvariant κ y.1 y.2.1)) (by
      rintro ⟨v, j, b | _ | k⟩
      exacts [ha .., (SubmoduleCard.submodule_gt_power_estimates Empty.elim fun _ => 1).le (by simp; omega) fun _ => rfl, hvImpl ..])
  have g2 := g1.comp (SubmoduleCard.product_submodules fun y : X × Bool => SubmoduleCard.submodule_gt_act (σ := σ) (n := 2 ^ J * γ + 1) (by omega)
    (fun j => (y.1, j, .inl y.2)) fun j k => (y.1, j, .inr k))
  have continuousLinearMapInProof := g2.comp (SubmoduleCard.submodule_card_power_estimates (s := 256) (g := fun x (y : X × (Fin (J + 1) ⊕ Bool × Fin (2 ^ J * γ + 1) × V)) =>
    y.2.elim (fun j : Fin (J + 1) => adjoinEqTop ((∀ b, x ((y.1, b), (Fin.mk _ (hc j (by omega) b)), none) = 0) ∧
      (j.1 = 0 ∨ ¬ ∀ b, x ((y.1, b), (Fin.mk _ (hc (j - 1) (by omega) b)), none) = 0)))
      fun z => x ((y.1, z.1), z.2.1, some z.2.2)) (by
    rintro ⟨v, j | z⟩
    · exact SubmoduleCard.submodule_gt_power_estimates (fun z : Bool × Bool => ((v, z.2), cond z.1 (Fin.mk _ (hc j (by omega) z.2))
        (Fin.mk _ (hc (j - 1) (by omega) z.2)), none)) fun x => adjoinEqTop ((∀ b, x (true, b) = 0) ∧
        (j.1 = 0 ∨ ¬ ∀ b, x (false, b) = 0))
    · exact (SubmoduleCard.submodule_gt_power_estimates (fun _ : Unit => _) fun x => x ()).le (by simp) fun _ => rfl))
  have subgroupIsomorphic := continuousLinearMapInProof.comp (SubmoduleCard.product_submodules fun j : Fin (J + 1) => SubmoduleCard.submodule_gt_act (σ := σ) (n := N) (by omega)
    (fun v => (v, .inl j)) fun v k => (v, .inr k))
  have decayLog := subgroupIsomorphic.comp (SubmoduleCard.submodule_card_power_estimates fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V => SubmoduleCard.submodule_gt_power_estimates
    (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun x => x ())
  refine decayLog.le ?_ fun κ => funext fun y => ?_
  · have a1 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
    have a2 : card (Σ j, Pl j) ≤ N * q ^ 1 := by
      rw [Fintype.card_sigma]
      exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (by simp; rw [mul_comm]; gcongr)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    have a3 : card ValuationSubringValuationCondition ≤ q := by omega
    clear g1 g2 continuousLinearMapInProof subgroupIsomorphic decayLog
    generalize 2 ^ J * γ + 1 = K, card (Σ j, Pl j) = P at *
    nb
  have e : ∀ v b i, ((canonicalHeightsPowerEstimates (ac κ v b) i).elim (0 : Option V → F) (fun j o => o.elim 1 (polynomialMvPolynomialElimCenterInvariant κ v j)) none = 0) =
      (dist_bound_power_estimates (ac κ v b) ≤ i) := fun v b i => by rw [← canonical_heights_iff_dist_bound]; cases canonicalHeightsPowerEstimates (ac κ v b) i <;> simp
  simp only [canonical_heights_identity_power_estimates, Sum.elim_inl, Sum.elim_inr, p_identity_power_estimates, e, Fin.val_castLE]
  change (canonicalHeightsPowerEstimates (MvPolynomialSubringCondition γ (ac κ) _) _).elim _ _ = Option.elim (β := _ → F) (canonicalHeightsPowerEstimates (MvPolynomialSubringCondition γ (ac κ) _) _) _ _ _
  cases canonicalHeightsPowerEstimates (MvPolynomialSubringCondition γ (ac κ) _) _
  · rfl
  · simp only [Option.elim_some]; cases canonicalHeightsPowerEstimates (ac κ _ _) _ <;> rfl

end
end ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
