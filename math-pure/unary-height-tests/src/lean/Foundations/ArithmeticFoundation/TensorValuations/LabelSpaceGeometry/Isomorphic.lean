-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks.AlgImpl
variable {k : ℕ} {Q : Type} (L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ)

def matrixNeNatAbs (w : Fin k → Fin 3) (z : WeierstrassCurveSubmodule → Fin k → Q) : ℚ := ∏ i, L (w i) fun l => z l i

theorem exp_integral_isomorphic (τ : Fin 3 → ℕ) :
    expIntegral L k τ = ∑ w : Fin k → Fin 3, if ∀ c, #{i | w i = c} = τ c then matrixNeNatAbs L w else 0 := by
  funext z
  rw [Finset.sum_apply]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> rfl

theorem cut_and_interior_coordinates_isomorphic [DecidableEq Q] (h : L 0 + L 1 + L 2 = cutAndInteriorCoordinates Q) :
    cutAndInteriorCoordinates (Fin k → Q) = ∑ w : Fin k → Fin 3, matrixNeNatAbs L w := by
  funext z
  have hsum : ∀ y, ∑ c, L c y = cutAndInteriorCoordinates Q y := fun y => by rw [Fin.sum_univ_three, ← h]; rfl
  simp only [Finset.sum_apply, matrixNeNatAbs]
  rw [← Fintype.prod_sum fun (i : Fin k) c => L c fun l => z l i]
  simp only [hsum, cutAndInteriorCoordinates, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun H i d => congrFun (H d) i, fun H d => funext fun i => H i d⟩

theorem sum_identity_isomorphic [Fintype Q] (w : Fin k → Fin 3) :
    ∑ z, |(matrixNeNatAbs L w z : ℝ)| = ∏ i, ∑ z, |(L (w i) z : ℝ)| := by
  rw [Fintype.prod_sum fun i z => |(L (w i) z : ℝ)|]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [matrixNeNatAbs, Rat.cast_prod, abs_prod]
  rfl

def UnivFilterConditionIsomorphic (w : Fin k → Fin 3) (M : Finset (Fin k)) : Prop :=
  (∀ i ∈ M, w i = 0) ∧ ∀ i ∉ M, w i = 0 → ∀ i' ∈ M, i' < i

theorem exists_succ_sdiff_nonempty_of_card_lt_card (w : Fin k → Fin 3) {μ : ℕ} (hμ : μ ≤ #{i | w i = 0}) : ∃ M, #M = μ ∧ UnivFilterConditionIsomorphic w M := by
  induction μ with
  | zero => exact ⟨∅, rfl, by simp [UnivFilterConditionIsomorphic]⟩
  | succ μ ih =>
    obtain ⟨M, hM, h0, hlt⟩ := ih (by omega)
    have hNeInProof : (({i | w i = 0} : Finset (Fin k)) \ M).Nonempty := sdiff_nonempty_of_card_lt_card (by omega)
    obtain ⟨a, ha, hminImpl⟩ := exists_min_image _ id hNeInProof
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, id, and_imp] at ha hminImpl
    refine ⟨insert a M, by rw [card_insert_of_notMem ha.2, hM], forall_mem_insert .. |>.2 ⟨ha.1, h0⟩, ?_⟩
    intro i hi hw
    rw [mem_insert, not_or] at hi
    exact forall_mem_insert .. |>.2 ⟨lt_of_le_of_ne (hminImpl i hw hi.2) (Ne.symm hi.1), hlt i hi.2 hw⟩

theorem UnivFilterConditionIsomorphic.isomorphic_impl {w : Fin k → Fin 3} {M M' : Finset (Fin k)} (h : UnivFilterConditionIsomorphic w M) (h' : UnivFilterConditionIsomorphic w M')
    (hc : #M = #M') : M = M' := by
  by_contra hNeInProof
  obtain ⟨a, ha, ha'⟩ := not_subset.1 fun hs : M ⊆ M' => hNeInProof (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨b, hb, hb'⟩ := not_subset.1 fun hs : M' ⊆ M => hNeInProof (eq_of_subset_of_card_le hs hc.le).symm
  exact lt_asymm (h'.2 a ha' (h.1 a ha) b hb) (h.2 b hb' (h'.1 b hb) a ha)

theorem powerset_card_identity (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    expIntegral L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * sum_mem_submodule_fin_inf L k τ M z := by
  simp only [sum_mem_submodule_fin_inf, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · obtain ⟨M, hM, hf⟩ := exists_succ_sdiff_nonempty_of_card_lt_card w (hμ.trans_eq (hw 0).symm)
    rw [sum_eq_single_of_mem M (mem_powersetCard_univ.2 hM), ite_eq_left ⟨hw, hf⟩, ← prod_mul_prod_compl M]
    · exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hf.1 i hi])
    · intro M' hM' hNeInProof
      rw [ite_eq_right fun H => hNeInProof (UnivFilterConditionIsomorphic.isomorphic_impl H.2 hf ((mem_powersetCard_univ.1 hM').trans hM.symm)),
        mul_zero]
  · exact (sum_eq_zero fun M _ => by rw [ite_eq_right fun H => hw H.1, mul_zero]).symm

theorem alg_eq (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : WeierstrassCurveSubmodule → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : sum_mem_submodule_fin_inf L k τ M z = sum_mem_submodule_fin_inf L k τ M z' := by
  refine sum_congr rfl fun w _ => if_congr Iff.rfl (prod_congr rfl fun i hi => ?_) rfl
  rw [funext fun l => h l i (mem_compl.1 hi)]

end GridTensorNetworks.AlgImpl

end ArithmeticProofFramework
