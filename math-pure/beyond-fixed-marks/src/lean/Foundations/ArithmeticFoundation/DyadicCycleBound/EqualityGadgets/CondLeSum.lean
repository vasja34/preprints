-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.RelativeInequalityAt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.LamEquivCondition
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open Fintype (card)

noncomputable section
attribute [local instance] Val.aevalEqZeroSValid
variable {J E H : Type} [Fintype J] [Fintype E] [Fintype H]

lemma mul_le_add_cond_le_sum (S : J → Prop) (h i : ℕ) : h * subgroupEquivEval (fun j => S j ∧ finrankLeMinpoly S j % h = i) ≤ subgroupEquivEval S + h := by
  have count : #{j | S j ∧ finrankLeMinpoly S j % h = i} ≤ #(range (subgroupEquivEval S / h + 1)) := by
    refine card_le_card_of_injOn (finrankLeMinpoly S · / h) (fun j hj => ?_) fun a ha b hb e => ?_
    · have hS : S j := (mem_filter.1 hj).2.1
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (card_lt_card_equiv_fin_lt hS).le))
    · obtain ⟨genSubgroupEquiv, aevalMemSubmodule⟩ := (mem_filter.1 ha).2
      obtain ⟨CoeffConstantZeroCondition, normLeC⟩ := (mem_filter.1 hb).2
      exact i_eq_j genSubgroupEquiv CoeffConstantZeroCondition (Nat.ext_div_mod e (aevalMemSubmodule.trans normLeC.symm))
  rw [card_range, ← dep_identity_cond_nonempty_of_card_le] at count
  exact (Nat.mul_le_mul_left _ count).trans (Nat.add_le_add_right (Nat.mul_div_le ..) _)

lemma sum_identity_cond_le_sum (S : J → Prop) (b : J → H) : subgroupEquivEval S = ∑ v, subgroupEquivEval fun j => S j ∧ b j = v := by
  simp only [sum_identity_cond_nonempty_of_card_le]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases S j <;> simp [*]

lemma add_identity_cond_le_sum (p : J × Bool → Prop) : subgroupEquivEval p = subgroupEquivEval (fun j => p (j, true)) + subgroupEquivEval fun j => p (j, false) := by
  simp only [sum_identity_cond_nonempty_of_card_le, Fintype.sum_prod_type_right, Fintype.sum_bool]

private lemma card_bound_cond_le_sum (a b : J → H) (u : H) (i : ℕ) :
    card H * subgroupEquivEval (fun j => a j = u ∧ finrankLeMinpoly (fun i => a i = a j ∧ b i = b j) j % card H = i) ≤
      subgroupEquivEval (a · = u) + card H * card H := by
  rw [sum_identity_cond_le_sum _ b, sum_identity_cond_le_sum (a · = u) b, mul_sum]
  calc _ ≤ ∑ v, (subgroupEquivEval (fun j => a j = u ∧ b j = v) + card H) := by
        refine sum_le_sum fun v _ => (Nat.mul_le_mul_left _ (cand_le ?_)).trans (mul_le_add_cond_le_sum _ _ i)
        rintro j ⟨⟨rfl, h⟩, rfl⟩
        exact ⟨⟨rfl, rfl⟩, h⟩
    _ = _ := by simp [sum_add_distrib]

lemma card_bound_nonempty [Nonempty H] (p : J × Bool → H) : ∃ c : J → H, ∀ u w,
    card H * subgroupEquivEval (fun e => p e = u ∧ c e.1 = w) ≤ subgroupEquivEval (p · = u) + 2 * (card H * card H) := by
  refine ⟨fun j => (Fintype.equivFin H).symm
    ⟨finrankLeMinpoly (fun i => p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w => ?_⟩
  have first := card_bound_cond_le_sum (fun j => p (j, true)) (fun j => p (j, false)) u (Fintype.equivFin H w)
  have second := card_bound_cond_le_sum (fun j => p (j, false)) (fun j => p (j, true)) u (Fintype.equivFin H w)
  simp only [and_comm (a := p (_, false) = p (_, false))] at second
  simp only [add_identity_cond_le_sum, Equiv.symm_apply_eq, Fin.ext_iff, mul_add]
  omega

lemma card_le_n [AddCommGroup H] {r β : ℕ} {p c : E → H} (h : ∀ u w, subgroupEquivEval (fun e => p e = u ∧ c e = w) ≤ r * β) :
    ∃ s : E → (Fin r × H) × Fin β, (fun e => (p e, s e)).Injective ∧ ∀ e, p e + (s e).1.2 = c e := by
  let σ : E → Fin r × Fin β := fun e => finProdFinEquiv.symm
    ⟨finrankLeMinpoly (fun i => p i = p e ∧ c i = c e) e, (card_lt_card_equiv_fin_lt ⟨rfl, rfl⟩).trans_le (h ..)⟩
  refine ⟨fun e => (((σ e).1, c e - p e), (σ e).2), fun i j hij => ?_, fun e => add_sub_cancel ..⟩
  simp only [Prod.mk.injEq] at hij
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := hij
  have hc : c i = c j := by rwa [hp, sub_left_inj] at hc
  have hr := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2 : σ i = σ j))
  simp only [hp, hc] at hr
  exact i_eq_j ⟨hp, hc⟩ ⟨rfl, rfl⟩ hr

lemma v_le_sum (M : ℕ) {h β : ℕ} (hh : 0 < h) (hβ : 0 < β) :
    ∃ r, M ≤ h * (r * β) ∧ h * (r * β) ≤ M + h * β := by
  refine ⟨M / (h * β) + 1, ?_, ?_⟩ <;> rw [mul_comm _ β, ← mul_assoc h]
  · exact (Nat.lt_mul_div_succ _ (by positivity)).le
  · rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _

lemma pow_bound_in_proof_cond_le_sum {h r β d ld C M t : ℕ} (hC : ld * d ≤ C * β) (hr : h * (r * β) ≤ M + t) :
    d * (h * (d * (r * h * ld) ^ 2)) ≤ C ^ 2 * (2 * (h * M ^ 2) + 2 * (h * t ^ 2)) :=
  calc _ = h * (r * h * (ld * d)) ^ 2 := by ring
    _ ≤ h * (r * h * (C * β)) ^ 2 := by gcongr
    _ = C ^ 2 * (h * (h * (r * β)) ^ 2) := by ring
    _ ≤ C ^ 2 * (h * (2 * (M ^ 2 + t ^ 2))) := by
        gcongr
        exact (Nat.pow_le_pow_left hr 2).trans add_sq_le
    _ = _ := by ring

lemma cond_le_sum (a b : J → H) : ∑ u, subgroupEquivEval (fun e : J × Bool => cond e.2 a b e.1 = u) ^ 2 ≤
    2 * (∑ u, subgroupEquivEval (a · = u) ^ 2 + ∑ u, subgroupEquivEval (b · = u) ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [add_identity_cond_le_sum]
  exact add_sq_le

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.LamEquivCondition
