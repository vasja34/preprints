-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.OrderDualIntegral
public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.EdgeSignType
import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.ToFunEn

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]

def filterDyadicCycleApproximation (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem filter_gt_filter (π : Equiv.Perm V) :
    MaxCondition (filterDyadicCycleApproximation π Y) (logIdentity (fun v b => cond b (π v) v) fun _ => Y) := by
  refine MaxCondition.intermediate_field_gt (fun v x => if π v = v → x.2 = x.1 then 1 else 0) (fun v x e => if e = v then x.2 else x.1)
    fun x => ?_
  push_cast
  rw [Fintype.prod_boole, logIdentity, ite_zero_mul_ite_zero, mul_one, filterDyadicCycleApproximation]
  refine if_congr ?_ rfl rfl
  rw [← forall_and]
  refine forall_congr' fun v => ?_
  by_cases hvImpl : π v = v
  · simp [hvImpl]
  · simp [hvImpl, Ne.symm hvImpl]

omit [DecidableEq V] [Fintype Y] in
theorem filter_identity_filter (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) : tensorPower n (filterDyadicCycleApproximation π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = filterDyadicCycleApproximation π W x := by
  rw [tensorPower, filterDyadicCycleApproximation]
  simp only [filterDyadicCycleApproximation, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem min_bound_filter (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  have key : ∀ (S : V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h : #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v hvImpl => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_univ, true_and] at hvImpl ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem filter_in_proof_filter {O : MemConstMaxMaxData} (h : ¬ MaxConditionLabelledTensor O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (hexpImpl : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π : Equiv.Perm V) :
    MemExpCondition O (filterDyadicCycleApproximation π (Fin (2 ^ β))) (edgeInProof en (Fin (2 ^ 4))) := by
  refine MemExpCondition.exp_bound_order_dual_integral integral_in_proof_edge_sign_type value_ne_zero_edge_sign_type fun F hF => ?_
  refine (F.finrank_bound (filter_gt_filter π).finrank_bound id).trans (le_trans ?_ (F.finrank_bound log_identity_gt.finrank_bound id))
  have key := sum_le_en h (fun v b => cond b (π v) v) en (fun _ => β) (fun _ => 4) (fun S _ => ?_) F hF
  · have differentiableOnEqExp : ∀ m : ℕ, Real.log (Fintype.card (Fin (2 ^ m))) = m * Real.log 2 := fun m => by simp
    simp only [F.log_identity, differentiableOnEqExp, ← mul_assoc, ← sum_mul, id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
    simpa only [mul_comm, Nat.cast_ofNat, ← mul_sum] using key
  · have h1 := Nat.mul_le_mul_left β (min_bound_filter π S)
    have h2 := hexpImpl S
    simp only [sum_const, nsmul_eq_mul, cond]
    norm_cast
    nlinarith

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory
