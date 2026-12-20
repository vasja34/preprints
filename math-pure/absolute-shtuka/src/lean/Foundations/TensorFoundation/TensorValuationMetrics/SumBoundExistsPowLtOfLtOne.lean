-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.LocPosCondition
public import TensorFoundation.TensorValuationMetrics.SumIteEqOfMemAddRight

@[expose] public section

namespace IntegralBoundCenCondition
variable [Val]
open Finset MulUnusedSectionVarsTheory
section
variable {k : ℕ}
lemma sum_bound_sum_bound_exists_pow_lt_of_lt_one (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (2 * 4 ^ a) → BinaryVector k, ∀ f : BinaryVector k → ℝ,
    ∑ v, ((∑ p, f (v + g p)) / (2 * 4 ^ a) - (∑ u, f u) / 2 ^ k) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2 := by
  obtain ⟨g, hg⟩ := range_eq_top_sum_ite_eq_of_mem_add_right a h
  let q : Fin (2 * 4 ^ a) ≃ Fin (4 ^ a) ⊕ Fin (4 ^ a) := Fintype.equivOfCardEq (by simp [two_mul])
  refine ⟨fun p => (q p).elim g 0, fun f => ?_⟩
  have d0_impl : (0:ℝ) < 4 ^ a := by positivity
  have par : ∀ c : BinaryVector k → ℝ, ∑ u, (∑ ξ, c ξ * matrixTensorValuationMetrics ℝ k ξ u) ^ 2 = 2 ^ k * ∑ ξ, c ξ ^ 2 := fun c => by
    simpa [matrix_identity_mv_polynomial_polynomial _ (0 : BinaryVector k), matrix_eq_one_sum_ite_eq_of_mem_add_right, ← sq] using conv c 0
  obtain ⟨c, c0, hc⟩ := cast_add_eq_v f
  rw [← c0, mul_div_cancel_right₀ _ (by positivity), sum_congr rfl (g := fun v => (∑ ξ, c ξ *
    ((∑ p, matrixTensorValuationMetrics ℝ k ξ (g p) + 4 ^ a) / (2 * 4 ^ a) - adjoinEqTop (ξ = 0)) * matrixTensorValuationMetrics ℝ k ξ v) ^ 2) fun v _ => ?_, par]
  · simp only [hc, par]
    rw [mul_left_comm, mul_sum _ _ (9 / 16 : ℝ)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun ξ _ => ?_) (by positivity)
    rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases e : ξ = 0
    · simp [e, matrix_eq_one_sum_ite_eq_of_mem_add_right, ← two_mul]; norm_num
    have := hg ξ e
    have l := card_nsmul_le_sum univ (fun p => matrixTensorValuationMetrics ℝ k ξ (g p)) (-1) fun p _ => by nlinarith [matrix_eq_one_mv_polynomial_polynomial (K := ℝ) ξ (g p)]
    simp at l
    simp only [e, value_eq_zero_equivalence_loc, sub_zero]
    rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
  · congr 1
    rw [q.sum_comp fun p => f (v + p.elim g 0)]
    simp only [mul_sub, sub_mul, sum_sub_distrib, mul_comm (c _) (adjoinEqTop _), mul_assoc (adjoinEqTop _), sum_identity_bool, matrix_eq_one_sum_ite_eq_of_mem_add_right,
      mul_one, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hc, matrix_identity_tensor_valuation_metrics, matrix_identity_mv_polynomial_polynomial _ (0 : BinaryVector k)]
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin _))), ← sum_add_distrib, sum_div]
    congr 1
    refine sum_congr rfl fun ξ _ => ?_
    simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
end
open hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open Fintype (card)

lemma pos_eq_loc {H : Type} [Fintype H] [AddCommGroup H] {D : ℕ} (hD : 0 < D) (g : Fin D → H) (hg : ∀ f : H → ℝ,
    ∑ v, ((∑ p, f (v - g p)) / D - (∑ u, f u) / card H) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2) (m : ℕ) :
    ∃ C : ℝ, ∀ (J : Type) [Fintype J] (loc : J → H) (S : J → Prop), ∃ (pos : ℕ → J → H) (mv : ℕ → J → Option (Fin D)),
      pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧ (∀ j, ¬ S j → pos m j = loc j) ∧
      D * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 ≤
        40 * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C ∧
      ∀ v, card H * (#{j | S j ∧ pos m j = v} : ℝ) ^ 2 ≤
        (40 + card H * (45 / 64) ^ m) * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C := by
  have H0 : (0:ℝ) < card H := by exact_mod_cast Fintype.card_pos
  have d0_impl : (0:ℝ) < D := by exact_mod_cast hD
  induction m with
  | zero =>
    refine ⟨0, fun J _ loc S => ⟨fun _ => loc, fun _ _ => none, rfl, by simp, by simp, by simp; positivity,
      fun v => ?_⟩⟩
    rw [add_zero]
    exact mul_le_mul (by simp) (single_le_sum (f := fun u => (#{j | S j ∧ loc j = u} : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ v)) (sq_nonneg _) (by positivity)
  | succ m ih =>
    obtain ⟨C, ih⟩ := ih
    refine ⟨5 / 4 * C + 10 * card H * (D + 1) ^ 2, fun J _ loc S => ?_⟩
    obtain ⟨γ, hγ⟩ : ∃ γ : H → ℕ, ∀ u, #{j | S j ∧ loc j = u} = γ u := ⟨_, fun _ => rfl⟩
    let existsFull : J → Option (Fin D) := fun j =>
      if S j then some ⟨finrankLeMinpoly (fun i => S i ∧ loc i = loc j) j % D, Nat.mod_lt _ hD⟩ else none
    let sMemMul := fun j => loc j + (existsFull j).elim 0 g
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ u, (γ u : ℝ)) / card H := ⟨_, rfl⟩
    have valueNeZeroLeMulOfPosLeft : 0 ≤ μ := by rw [hμ]; positivity
    obtain ⟨pos, mv, a1, a2, a3, a4Impl, ackBoundPostCarrier⟩ := ih J sMemMul fun j =>
      S j ∧ ⌈μ⌉₊ + D ≤ finrankLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j
    have b1_impl : ∀ u p, (#{j | loc j = u ∧ existsFull j = some p} : ℝ) ≤ γ u / D + 1 := fun u p => by
      have k : ∀ j, loc j = u ∧ existsFull j = some p → (S j ∧ loc j = u) ∧ finrankLeMinpoly (fun i => S i ∧ loc i = u) j % D = p := by
        rintro j ⟨rfl, h⟩; simpa [existsFull, Fin.ext_iff] using h
      have := card_le_card_of_injOn (s := {j | loc j = u ∧ existsFull j = some p}) (t := range (γ u / D + 1))
        (fun j => finrankLeMinpoly (fun i => S i ∧ loc i = u) j / D) (fun j hj => by
          have := card_lt_card_equiv_fin_lt (S := fun i => S i ∧ loc i = u) (k j (by simpa using hj)).1
          simpa [Nat.lt_succ_iff] using Nat.div_le_div_right (this.le.trans_eq (by convert hγ u)))
        fun i hi j hj e => by
          have a := k i (by simpa using hi); have b := k j (by simpa using hj)
          exact i_eq_j (S := fun i => S i ∧ loc i = u) a.1 b.1 (Nat.ext_div_mod e (a.2.trans b.2.symm))
      refine (Nat.cast_le.2 this).trans ?_
      simpa using Nat.cast_div_le
    have b2_impl : ∀ v, (#{j | S j ∧ sMemMul j = v} : ℝ) ≤ (∑ p, (γ (v - g p) : ℝ)) / D + D := fun v => by
      refine le_trans ?_ ((sum_le_sum fun p (_ : p ∈ univ) => b1_impl (v - g p) p).trans_eq (by
        simp [sum_add_distrib, sum_div]))
      rw [← Nat.cast_sum, Nat.cast_le]
      refine le_trans (card_le_card fun j hj => ?_) card_biUnion_le
      obtain ⟨h, rfl⟩ : S j ∧ sMemMul j = v := by simpa using hj
      simp [sMemMul, existsFull, h]
    have b3_impl : ∑ v, (#{j | (S j ∧ ⌈μ⌉₊ + D ≤ finrankLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j) ∧ sMemMul j = v} : ℝ) ^ 2 ≤
        9 / 16 * ∑ v, (γ v : ℝ) ^ 2 := by
      refine (sum_le_sum fun v _ => ?_).trans (hg _)
      have := card_le_card_of_injOn (s := {j | (S j ∧ ⌈μ⌉₊ + D ≤ finrankLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j) ∧
        sMemMul j = v}) (t := Ico (⌈μ⌉₊ + D) #{j | S j ∧ sMemMul j = v}) (finrankLeMinpoly fun i => S i ∧ sMemMul i = v) (fun j hj => by
          obtain ⟨⟨a, b⟩, rfl⟩ := (mem_filter.1 hj).2
          exact mem_Ico.2 ⟨b, (card_lt_card_equiv_fin_lt (S := fun i => S i ∧ sMemMul i = sMemMul j) ⟨a, rfl⟩).trans_eq (by congr)⟩)
        fun i hi j hj => i_eq_j ⟨(mem_filter.1 hi).2.1.1, (mem_filter.1 hi).2.2⟩
          ⟨(mem_filter.1 hj).2.1.1, (mem_filter.1 hj).2.2⟩
      rw [Nat.card_Ico] at this
      generalize #{j | (S j ∧ ⌈μ⌉₊ + D ≤ finrankLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j) ∧ sMemMul j = v} = t at this
      rcases t.eq_zero_or_pos with rfl | h
      · simpa using sq_nonneg _
      have : ((t + (⌈μ⌉₊ + D) : ℕ) : ℝ) ≤ _ := (Nat.cast_le.2 (by omega)).trans (b2_impl v)
      have := Nat.le_ceil μ
      rw [← hμ]; push_cast at *
      exact pow_le_pow_left₀ t.cast_nonneg (by linarith) 2
    have b4_impl : card H * μ ^ 2 ≤ ∑ v, (γ v : ℝ) ^ 2 := by
      rw [hμ, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq H0.le).trans_eq (by rw [card_univ]; ring)
    have hPowIdentitySumBoundExistsPowLtOfLtOne : ∀ x y z w : ℝ, 0 ≤ x → x ≤ y + z + w → x ^ 2 ≤ 10 * y ^ 2 + 10 * z ^ 2 + 5 / 4 * w ^ 2 :=
      fun x y z w h h' => (pow_le_pow_left₀ h h' 2).trans (by
        nlinarith [sq_nonneg (y - z), sq_nonneg (4 * (y + z) - w)])
    have LatticeSubmoduleCondition : 0 ≤ ∑ v, (γ v : ℝ) ^ 2 := by positivity
    simp only [hγ]
    refine ⟨fun i => i.casesOn loc pos, fun i => i.casesOn existsFull mv, rfl, ?_, fun j hj =>
      (a3 j fun h => hj h.1).trans (by simp [sMemMul, existsFull, hj]), ?_, fun v => ?_⟩
    · rintro (_ | i) j
      exacts [congrFun a1 j, a2 i j]
    · simp only [Fin.sum_univ_succ]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun p _ => hPowIdentitySumBoundExistsPowLtOfLtOne _ (γ u / D) 1
        (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) (add_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (add_le_add (b1_impl u p) le_rfl)) d0_impl.le).trans ?_
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
        ← sum_div]
      rw [mul_add, mul_add, show (D:ℝ) * (10 * (D * ((∑ v, (γ v : ℝ) ^ 2) / D ^ 2))) = 10 * ∑ v, (γ v : ℝ) ^ 2 by
        field_simp]
      have := a4Impl.trans (add_le_add_left (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans b3_impl) (by norm_num)) _)
      nlinarith [mul_pos H0 d0_impl]
    · have := card_le_card_of_injOn (s := {j | S j ∧ sMemMul j = v ∧ finrankLeMinpoly (fun i => S i ∧ sMemMul i = v) j < ⌈μ⌉₊ + D})
        (t := range (⌈μ⌉₊ + D)) (finrankLeMinpoly fun i => S i ∧ sMemMul i = v) (fun j hj => mem_range.2 (mem_filter.1 hj).2.2.2)
        fun i hi j hj => i_eq_j ⟨(mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2.1⟩
          ⟨(mem_filter.1 hj).2.1, (mem_filter.1 hj).2.2.1⟩
      have k : #{j | S j ∧ pos m j = v} ≤ ⌈μ⌉₊ + D + #{j | (S j ∧ ⌈μ⌉₊ + D ≤ finrankLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j)
          ∧ pos m j = v} := by
        refine le_trans ((card_le_card fun j hj => ?_).trans (card_union_le ..))
          (Nat.add_le_add_right (this.trans_eq (card_range _)) _)
        have := a3 j
        simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
        by_cases e : ⌈μ⌉₊ + D ≤ finrankLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j
        · exact .inr ⟨⟨hj.1, e⟩, hj.2⟩
        · obtain rfl : sMemMul j = v := (this fun h => e h.2).symm.trans hj.2
          exact .inl ⟨hj.1, rfl, not_le.1 e⟩
      have k2Impl := mul_le_mul_of_nonneg_left (hPowIdentitySumBoundExistsPowLtOfLtOne _ μ (D + 1) _ (Nat.cast_nonneg _) (((Nat.cast_le (α := ℝ)).2 k).trans (by
        rw [Nat.cast_add, Nat.cast_add]; exact add_le_add_left (by linarith [Nat.ceil_lt_add_one valueNeZeroLeMulOfPosLeft]) _))) H0.le
      have k3 := (ackBoundPostCarrier v).trans (add_le_add_left (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans b3_impl)
        (by positivity)) _)
      replace k3 := (le_of_eq (by congr!) : card H * (#{j | (S j ∧ ⌈μ⌉₊ + D ≤
        finrankLeMinpoly (fun i => S i ∧ sMemMul i = sMemMul j) j) ∧ pos m j = v} : ℝ) ^ 2 ≤ _).trans k3
      refine k2Impl.trans ?_
      rw [pow_succ _ m]
      nlinarith

theorem sum_bound_exists_pow_lt_of_lt_one : LocPosCondition := by
  intro a k h
  obtain ⟨g, hg⟩ := sum_bound_sum_bound_exists_pow_lt_of_lt_one a h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ) < 1 / 2 ^ k) (by norm_num : (45 / 64 : ℝ) < 1)
  obtain ⟨C, hC⟩ := pos_eq_loc (by positivity) g (fun f => by
    have e : ∀ v w : BinaryVector k, v - w = v + w := fun v w => funext fun i => CharTwo.sub_eq_add ..
    simp only [e]; convert hg f <;> simp) m
  refine ⟨g, m, ⌈C⌉₊, fun J _ loc => ?_⟩
  obtain ⟨pos, mv, a1, a2, -, a4Impl, ackBoundPostCarrier⟩ := hC J loc fun _ => True
  have := Nat.le_ceil C
  rw [lt_div_iff₀' (by positivity)] at hm
  have LatticeSubmoduleCondition : 0 ≤ ∑ u, (#{j | loc j = u} : ℝ) ^ 2 := by positivity
  refine ⟨pos, mv, a1, a2, (Nat.cast_le (α := ℝ)).1 ?_, fun v => (Nat.cast_le (α := ℝ)).1 ?_⟩
  · have b : (2 * 4 ^ a : ℕ) * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 ≤
      40 * ∑ u, (#{j | loc j = u} : ℝ) ^ 2 + C := by convert a4Impl; simp
    have : 0 ≤ 4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 := by positivity
    push_cast at b ⊢; linarith
  · have b : 2 ^ k * (#{j | pos m j = v} : ℝ) ^ 2 ≤
      (40 + 2 ^ k * (45 / 64) ^ m) * ∑ u, (#{j | loc j = u} : ℝ) ^ 2 + C := by convert ackBoundPostCarrier v <;> simp
    push_cast; nlinarith
end IntegralBoundCenCondition
