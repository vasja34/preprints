-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.SumsOverCutAndInteriorCoordinates

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

variable {D j l s : ℕ} {p : AddMonoidAlgebraData}

def elimInlAevalIff (e : Fin (2 ^ l) ≃ BinaryVector l) (a : ElimSumsOverCutAndInteriorCoordinates → SubmoduleIdealMvPowerSeries l) :
    Fin (2 ^ l) ⊕ AddSubgroupInProof 4 (2 ^ l) ⊕ Bool × AddSubgroupInProof (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma sum_identity_aeval_iff (e : Fin (2 ^ l) ≃ BinaryVector l) (f : (Fin (2 ^ l) → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ θ, f θ = ∑ θ : SubmoduleIdealMvPowerSeries l, f fun k => θ (e k) :=
  ((e.arrowCongr (Equiv.refl F)).symm.sum_comp f).symm
lemma sum_equiv_gt (e : Fin (2 ^ l) ≃ BinaryVector l) (f : (Fin 4 → AddSubgroupInProof (4 + 1) (2 ^ l) → F) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → SubmoduleIdealMvPowerSeries l, f fun v q => u v q.1 (e q.2) :=
  Fintype.sum_equiv ⟨fun u v q k => u v (q, e.symm k), fun u v q => u v q.1 (e q.2), fun _ => by simp,
    fun _ => by simp⟩ _ _ fun _ => by simp

variable [Val]

lemma inr_eq_elim_equality_gadgets (h : ArithmeticAbelianHeightsValCondition D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (ElimSumsOverCutAndInteriorCoordinates → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) (G : Bool → (Fin 4 → Fin 4 → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame),
      (∀ c v, GateCondition D j s (A c v)) ∧ (∀ b, GateCondition D j s fun a : Fin 4 × Fin 4 → SubmoduleIdealMvPowerSeries l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, ConstVarSaturationData D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, isPullbackSpecSumsOverCutAndInteriorCoordinates (A c) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, hAuxBnd, realAevalIff, cls, zero, triImpl⟩ := h
  let e : Fin (2 ^ l) ≃ BinaryVector l := Fintype.equivOfCardEq (by simp)
  let X : (Fin 4 → Fin 4 → SubmoduleIdealMvPowerSeries l) → Fin 4 × AddSubgroupInProof 4 (2 ^ l) → F := fun x q => x q.1 q.2.1 (e q.2.2)
  refine ⟨fun c v a => A c v (elimInlAevalIff e a), fun b x => G b (X x), fun c v => ⟨?_, fun a => hAuxBnd ..⟩,
    fun b => ⟨submodule_gt_ring (hG b) fun q => ((q.1, q.2.1), e q.2.2), fun a => ⟨(triImpl _).ep_impl (some b), realAevalIff ..⟩⟩,
    fun c c' v v' y y' k k' hy => cls _ _ _ _ _ _ k k' fun i => congrFun hy _,
    fun c v y k b q hq => funext fun i => ?_, fun x => ?_⟩
  · exact (hA c v).comp (g := fun x => elimInlAevalIff e fun i k => x (i, k)) (by rintro (_ | _ | _) <;> exact CompCondition.exists_arithmetic_abelian_heights _)
  · simpa [elimInlAevalIff] using zero c v _ k b (q, e.symm i) hq
  · convert triImpl (X x) using 1
    · simp only [X, funext_iff, Prod.forall, e.surjective.forall]
    · funext st
      rcases st with _ | b
      · simp only [submoduleValCondition, Option.elim_none, isPullbackSpecSumsOverCutAndInteriorCoordinates, sum_identity_aeval_iff e, sum_equiv_gt e]
        refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun u _ =>
          prod_congr rfl fun v _ => congrArg _ ?_
        ext (_ | _ | _) <;> rfl
      · rfl

def AevalIffEqualityGadgets (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma card_identity_aeval_iff (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, AevalIffEqualityGadgets hi p.2} = card (Fin (elimRow hi (.inl hi))) := by
  unfold AevalIffEqualityGadgets
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [elimRow]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [elimRow]

lemma inr_eq_elim_aeval_iff (h : ArithmeticAbelianHeightsValCondition D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (ElimSumsOverCutAndInteriorCoordinates → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) (G : Bool → (Fin 4 → Fin 4 → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame),
      (∀ hi v, GateCondition D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, GateCondition D j s fun a : Fin 4 × Fin 4 → SubmoduleIdealMvPowerSeries l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ AevalIffEqualityGadgets hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, ConstVarSaturationData D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (isPullbackSpecSumsOverCutAndInteriorCoordinates (B false) x + isPullbackSpecSumsOverCutAndInteriorCoordinates (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, cls, zero, triImpl⟩ := inr_eq_elim_equality_gadgets h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G, ?_, hG, ?_, fun x => ?_⟩
  · rintro (_ | _) v
    · exact (hA _ v).mono (by omega)
    · exact (GateCondition.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · rintro (_ | _) v y k q hq <;> simp only [AevalIffEqualityGadgets, Bool.false_eq_true, ite_true, ite_false] at hq
    · exact zero _ v y k _ q (by simp; omega)
    · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero k
      exact zero _ v y hc _ q (by simp; omega)
  · have low : isPullbackSpecSumsOverCutAndInteriorCoordinates (fun v y => ∑ c : Fin 4, A c.castSucc v y) x = ∑ c : Fin 4, isPullbackSpecSumsOverCutAndInteriorCoordinates (A c.castSucc) x := by
      simp only [isPullbackSpecSumsOverCutAndInteriorCoordinates]
      rw [sum_comm (s := univ (α := Fin 4))]
      refine sum_congr rfl fun θ _ => ?_
      rw [sum_comm (s := univ (α := Fin 4))]
      exact sum_congr rfl fun u _ => prod_sum_eq_sum_prod_of_unique_support _ fun c c' v v' k k' =>
        Fin.castSucc_injective _ (cls _ _ _ _ _ _ k k' rfl)
    convert triImpl x using 3
    rw [Fin.sum_univ_castSucc, ← low, add_comm]
    rfl

theorem exists_row_side (h : ArithmeticAbelianHeightsValCondition D j p 4 (2 ^ l) s) :
    ∃ A : IsCompactIsOpenCondition (SubmoduleIdealMvPowerSeries l), SubmoduleElimConditionOrderReductionHypotheses D j p A ∧ ∀ row st side, GateCondition D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, zero, triImpl⟩ := inr_eq_elim_aeval_iff h
  have hw : 0 < 2 ^ l := by positivity
  have good := fun hi => ElimRowCondition.aeval_eq_range (hB hi) (AevalIffEqualityGadgets hi) (zero hi) (card_identity_aeval_iff hi)
  have mvPolynomialIffEval : ∀ row st, ElimRowCondition D j (1000 * (s + 2 ^ l)) row (Fin (elimRow row st))
      (Sum.elim (fun hi => isPullbackSpecSumsOverCutAndInteriorCoordinates (B hi)) G st) := by
    rintro row (hi | b)
    · by_cases e : row = hi
      · subst e
        exact (good row).mono (by omega)
      · have : elimRow hi (.inl hi) * 2 ^ l ≤ 7 * 2 ^ l := Nat.mul_le_mul_right _ (by cases hi <;> decide)
        exact (ElimRowCondition.row_in_proof_sums_over_cut_and_interior_coordinates (good hi).inl_gt (by simp [elimRow, e])).mono (by rw [Fintype.card_fin]; omega)
    · exact (ElimRowCondition.row_in_proof_sums_over_cut_and_interior_coordinates (hG b) (by simp [elimRow])).mono (by omega)
  choose A h1 h2 using mvPolynomialIffEval
  exact ⟨A, ⟨Sum.elim (fun hi => isPullbackSpecSumsOverCutAndInteriorCoordinates (B hi)) G, triImpl, h2⟩, h1⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
