-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.DivNatProdBoole
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.Isomorphic

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks.AlgImpl

section NumberFieldLogHeightCondition
variable {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin 3 → ℚ)

theorem prod_identity_flat_prod_sum (S : Finset P) :
    ∑ w : P → Fin 3, (if ({p | w p = 2} : Finset P) = S then ∏ p, f p (w p) else 0) =
      ∏ p, if p ∈ S then f p 2 else f p 0 + f p 1 := by
  have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) = ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := by
    intro p
    by_cases h : p ∈ S <;> simp [h, Fin.sum_univ_three]
  simp only [hp, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  simp [Finset.ext_iff]

theorem prod_mem_add_subgroup (hs : ∀ p, ∃ n : ℤ, f p 0 + f p 1 + f p 2 = n) (h2 : ∀ p, ∃ n : ℤ, f p 2 = 2 * n) (A : ℕ) :
    ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  choose m hm using hs
  choose n hn using h2
  have hProdIdentityFlatProdSum : ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) =
      ∑ S : Finset P, if A ≤ #S then ∏ p, (if p ∈ S then f p 2 else f p 0 + f p 1) else 0 := by
    rw [← sum_fiberwise univ fun w : P → Fin 3 => ({p | w p = 2} : Finset P)]
    refine sum_congr rfl fun S _ => ?_
    rw [← prod_identity_flat_prod_sum, sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_filter]
    split_ifs <;> simp
  rw [hProdIdentityFlatProdSum]
  refine sum_mem fun S _ => ?_
  split_ifs with hS
  · refine ⟨2 ^ (#S - A) * ∏ p, if p ∈ S then n p else m p - 2 * n p, ?_⟩
    have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) =
        (if p ∈ S then 2 else 1) * ((if p ∈ S then n p else m p - 2 * n p : ℤ) : ℚ) := by
      intro p
      split_ifs
      · exact hn p
      · push_cast; linarith [hm p, hn p]
    simp only [hp, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, zsmul_eq_mul]
    rw [← pow_sub_mul_pow (2 : ℚ) hS]
    push_cast
    ring
  · exact zero_mem _

end NumberFieldLogHeightCondition

theorem mul_identity_flat_prod_sum (θ : ℝ) (A : ℕ) :
    ∃ m t : ℤ, 0 ≤ (t : ℝ) / 2 ^ A ∧ (t : ℝ) / 2 ^ A ≤ 1 ∧ |θ - m - t / 2 ^ A| ≤ 1 / 2 ^ A := by
  have hp : (0 : ℝ) < 2 ^ A := by positivity
  have h0 := Int.fract_nonneg θ
  have h1 := Int.fract_lt_one θ
  have h2 := Int.floor_le (Int.fract θ * 2 ^ A)
  have h3 := Int.lt_floor_add_one (Int.fract θ * 2 ^ A)
  refine ⟨⌊θ⌋, ⌊Int.fract θ * 2 ^ A⌋, by positivity, ?_, ?_⟩
  · rw [div_le_one hp]; nlinarith
  · rw [Int.self_sub_floor, sub_div' hp.ne', abs_div, abs_of_pos hp, abs_of_nonneg (by linarith)]
    gcongr
    linarith

abbrev SubGenBotBotMemCases (g k j : ℕ) := Fin j → LamDenseIsDenseLamData g → Fin k → Fin 3

abbrev ElimInrConditionGetLeftBind (g k j : ℕ) := Fin j × LamDenseIsDenseLamData g × Fin k

variable {g k j : ℕ} {Q : Type}

theorem card_pos_flat_prod_sum : Fintype.card (ElimInrConditionGetLeftBind g k j) = j * k * g ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  ring

def flat : SubGenBotBotMemCases g k j ≃ (ElimInrConditionGetLeftBind g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)

def ackBound (ω : SubGenBotBotMemCases g k j) (c : Fin 3) : ℕ := #{p | flat ω p = c}

theorem ack_bound_eq_sum (ω : SubGenBotBotMemCases g k j) (c : Fin 3) : ackBound ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [ackBound, card_filter, Fintype.sum_prod_type]
  rfl

def cardEqGenus (ω : SubGenBotBotMemCases g k j) (i : Fin j) : GeneratorsCondition g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem ack_bound_iff (ω : SubGenBotBotMemCases g k j) (A A' : ℕ) :
    cardEqGenus ω ∈ comapBoundZeroLeOneLe g k j A A' ↔ ackBound ω 2 < A ∧ ackBound ω 1 < A' := by
  have h : ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s => by
    rw [← card_eq_sum_card_fiberwise (t := univ) fun _ _ => mem_univ _, card_univ, Fintype.card_fin]
  simp [comapBoundZeroLeOneLe, cardEqGenus, ack_bound_eq_sum, h]

variable [Fintype Q] [DecidableEq Q] (L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ)

def valueImpl (ω : SubGenBotBotMemCases g k j) (x : MvPolynomialMatrix g → Fin j → Fin k → Q) : ℚ :=
  ∏ i, algebraMapIdentitySumProductFormulas (fun s => matrixNeNatAbs L (ω i s)) fun e => x e i

theorem value_identity_flat_prod_sum (h : L 0 + L 1 + L 2 = cutAndInteriorCoordinates Q) (x : MvPolynomialMatrix g → Fin j → Fin k → Q) :
    tensorPower j (evalIdentityCutAndInteriorCoordinates g (Fin k → Q)) x = ∑ ω : SubGenBotBotMemCases g k j, valueImpl L ω x := by
  rw [← cut_and_interior_coordinates_eq_eval, cut_and_interior_coordinates_isomorphic L h, alg_polynomial_gt]
  simp only [tensorPower, Finset.sum_apply, Fintype.prod_sum, valueImpl]

theorem push_identity_log_identity_log_condition (τ : GeneratorsCondition g k) : elimEqMatrix L τ = ∑ w : LamDenseIsDenseLamData g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then algebraMapIdentitySumProductFormulas fun s => matrixNeNatAbs L (w s) else 0 := by
  simp only [elimEqMatrix, exp_integral_isomorphic]
  rw [alg_polynomial_gt]
  refine sum_congr rfl fun w _ => ?_
  rw [ite_true_not_forall_gt]

theorem integral_in_proof_flat_prod_sum (τ : Fin j → GeneratorsCondition g k) (x : MvPolynomialMatrix g → Fin j → Fin k → Q) :
    integralInProof (X := fun _ _ => Fin k → Q) (fun i => elimEqMatrix L (τ i)) x =
      ∑ ω : SubGenBotBotMemCases g k j, if cardEqGenus ω = τ then valueImpl L ω x else 0 := by
  simp only [integralInProof, push_identity_log_identity_log_condition, Finset.sum_apply, Fintype.prod_sum, ite_apply, Pi.zero_apply,
    Fintype.prod_ite_zero, valueImpl]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [funext_iff, cardEqGenus, Fin.ext_iff]

theorem sum_mem_integral (A A' : ℕ) (x : MvPolynomialMatrix g → Fin j → Fin k → Q) :
    ∑ τ ∈ comapBoundZeroLeOneLe g k j A A', integralInProof (X := fun _ _ => Fin k → Q) (fun i => elimEqMatrix L (τ i)) x =
      ∑ ω : SubGenBotBotMemCases g k j, if ackBound ω 2 < A ∧ ackBound ω 1 < A' then valueImpl L ω x else 0 := by
  simp only [integral_in_proof_flat_prod_sum]
  rw [sum_comm]
  simp only [sum_ite_eq, ack_bound_iff]

theorem integrable_eq_exp (ω : SubGenBotBotMemCases g k j) (x : MvPolynomialMatrix g → Fin j → Fin k → Q) :
    valueImpl L ω x = ∑ E : Fin j → MeasureProdCondition g → Fin k → Q, if ∀ i p, E i (lastInProof p) = x p i then
      ∏ p : ElimInrConditionGetLeftBind g k j, L (flat ω p) (fun l => E p.1 (succCastSucc p.2.1 l) p.2.2) else 0 := by
  simp only [valueImpl, algebraMapIdentitySumProductFormulas, Fintype.prod_sum, Fintype.prod_ite_zero, Fintype.prod_prod_type, matrixNeNatAbs]
  refine sum_congr rfl fun E _ => ?_
  congr

variable {L} {e b : ℝ}

theorem ack_bound_eq_pow (h : ArithmeticCondition L e b) (A : ℕ) (x : MvPolynomialMatrix g → Fin j → Fin k → Q) :
    ∃ n : ℤ, ∑ ω : SubGenBotBotMemCases g k j, (if A ≤ ackBound ω 2 then valueImpl L ω x else 0) = 2 ^ A * n := by
  have hs : ∀ z, ∃ n : ℤ, L 0 z + L 1 z + L 2 z = n := fun z => by
    refine ⟨if ∀ i, z (i, true) = z (i, false) then 1 else 0, (congrFun h.sum z).trans ?_⟩
    rw [cutAndInteriorCoordinates]
    split_ifs <;> simp
  suffices H : ∑ ω : SubGenBotBotMemCases g k j, (if A ≤ ackBound ω 2 then valueImpl L ω x else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) by
    obtain ⟨n, hn⟩ := H
    exact ⟨n, by rw [← hn, mul_comm]; exact zsmul_eq_mul ..⟩
  have hswap : ∑ ω : SubGenBotBotMemCases g k j, (if A ≤ ackBound ω 2 then valueImpl L ω x else 0) =
      ∑ E : Fin j → MeasureProdCondition g → Fin k → Q, if ∀ i p, E i (lastInProof p) = x p i then
        ∑ w : ElimInrConditionGetLeftBind g k j → Fin 3, (if A ≤ #{p | w p = 2} then
          ∏ p : ElimInrConditionGetLeftBind g k j, L (w p) (fun l => E p.1 (succCastSucc p.2.1 l) p.2.2) else 0) else 0 := by
    simp only [integrable_eq_exp, ← flat.sum_comp, Finset.ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => sum_congr rfl fun ω _ => ?_
    rw [ackBound, ← ite_and, ← ite_and]
    exact if_congr and_comm rfl rfl
  rw [hswap]
  refine sum_mem fun E _ => ?_
  split_ifs
  · exact prod_mem_add_subgroup (fun (p : ElimInrConditionGetLeftBind g k j) c => L c fun l => E p.1 (succCastSucc p.2.1 l) p.2.2) (fun _ => hs _)
      (fun _ => h.even _) A
  · exact zero_mem _

theorem ArithmeticCondition.value_nonneg_labelled_tensor (h : ArithmeticCondition L e b) : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans h.small

theorem value_le_pow_flat_prod_sum (h : ArithmeticCondition L e b) {A' : ℕ} {ω : SubGenBotBotMemCases g k j} (hω : A' ≤ ackBound ω 1)
    (x : MvPolynomialMatrix g → Fin j → Fin k → Q) : |(valueImpl L ω x : ℝ)| ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := ArithmeticCondition.value_nonneg_labelled_tensor h
  have hb := h.one_le
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hω
  have hnorm : ∀ p, ∑ z, |(L (flat ω p) z : ℝ)| ≤ if p ∈ S then e else b := by
    intro p
    split_ifs with hp
    · rw [(mem_filter.1 (hS hp)).2]; exact h.small
    · generalize flat ω p = c
      fin_cases c
      exacts [h.first, h.small.trans (h.le_one.trans hb), h.last]
  calc |(valueImpl L ω x : ℝ)| ≤ ∏ i, ∏ s, ∑ z, |(matrixNeNatAbs L (ω i s) z : ℝ)| := by
        rw [valueImpl, Rat.cast_prod, abs_prod]
        exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => sum_bound_exists_top_gt _ _
    _ = ∏ p, ∑ z, |(L (flat ω p) z : ℝ)| := by
        simp only [sum_identity_isomorphic, Fintype.prod_prod_type]
        rfl
    _ ≤ ∏ p, if p ∈ S then e else b := prod_le_prod₀ (fun _ _ => by positivity) fun p _ => hnorm p
    _ = e ^ #S * b ^ (j * k * g ^ 2 - #S) := by
        rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, ← card_pos_flat_prod_sum, ← card_compl]
        congr 3
        ext p
        simp

theorem ack_bound_value (h : ArithmeticCondition L e b) (A A' : ℕ) (x : MvPolynomialMatrix g → Fin j → Fin k → Q) :
    |((∑ ω : SubGenBotBotMemCases g k j, if ackBound ω 2 < A ∧ A' ≤ ackBound ω 1 then valueImpl L ω x else 0 : ℚ) : ℝ)| ≤
      3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := ArithmeticCondition.value_nonneg_labelled_tensor h
  have hb := zero_le_one.trans h.one_le
  have hcard : Fintype.card (SubGenBotBotMemCases g k j) = 3 ^ (j * k * g ^ 2) := by
    rw [Fintype.card_congr flat, Fintype.card_fun, Fintype.card_fin, card_pos_flat_prod_sum]
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (e ^ A' * b ^ (j * k * g ^ 2 - A')) ?_).trans_eq ?_)
  · intro ω _
    split_ifs with hω
    · exact value_le_pow_flat_prod_sum h hω.2 x
    · rw [Rat.cast_zero, abs_zero]; positivity
  · rw [card_univ, hcard, nsmul_eq_mul, ← mul_assoc]
    norm_cast

theorem power_series_expand (h : ArithmeticCondition L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (MvPolynomialMatrix g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * tensorPower j (evalIdentityCutAndInteriorCoordinates g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ comapBoundZeroLeOneLe g k j A A', (integralInProof (X := fun _ _ => Fin k → Q) (fun i => elimEqMatrix L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨m, t, ht0Impl, ht1Impl, hθ⟩ := mul_identity_flat_prod_sum θ A
  choose n hn using fun x : MvPolynomialMatrix g → Fin j → Fin k → Q => ack_bound_eq_pow h A x
  have hu : ∀ x : MvPolynomialMatrix g → Fin j → Fin k → Q, ∃ u : ℤ, tensorPower j (evalIdentityCutAndInteriorCoordinates g (Fin k → Q)) x = u ∧ |(u : ℝ)| ≤ 1 := by
    intro x
    rw [eval_identity_identity_div_nat_prod_boole]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose u hu hu1 using hu
  refine ⟨t / 2 ^ A, fun x => m * u x + t * n x, fun x => ?_⟩
  have hdrop := ack_bound_value h A A' x
  rw [← Rat.cast_sum, sum_mem_integral]
  set mvPolynomialIff := ∑ ω : SubGenBotBotMemCases g k j, if ackBound ω 2 < A ∧ ackBound ω 1 < A' then valueImpl L ω x else 0 with hkp
  set comapInProof := ∑ ω : SubGenBotBotMemCases g k j, if ackBound ω 2 < A ∧ A' ≤ ackBound ω 1 then valueImpl L ω x else 0 with hdr
  have hallImpl : (u x : ℚ) = 2 ^ A * n x + mvPolynomialIff + comapInProof := by
    rw [← hu, value_identity_flat_prod_sum L h.sum, ← hn, hkp, hdr, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h2 : A ≤ ackBound ω 2 <;> by_cases h1 : A' ≤ ackBound ω 1 <;> simp only [← not_le, h1, h2] <;> simp
  have hAlgebraMapEqByFlatProdSum : (mvPolynomialIff : ℝ) = u x - 2 ^ A * n x - comapInProof := by
    have : ((u x : ℚ) : ℝ) = ((2 ^ A * n x + mvPolynomialIff + comapInProof : ℚ) : ℝ) := congrArg _ hallImpl
    push_cast at this
    linarith
  have hidImpl : θ * ((tensorPower j (evalIdentityCutAndInteriorCoordinates g (Fin k → Q)) x : ℚ) : ℝ) - t / 2 ^ A * (mvPolynomialIff : ℝ) - ((m * u x + t * n x : ℤ) : ℝ) =
      (θ - m - t / 2 ^ A) * u x + t / 2 ^ A * comapInProof := by
    rw [hu, hAlgebraMapEqByFlatProdSum]
    push_cast
    field_simp
    ring
  rw [hidImpl]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu1 x)).trans hθ
  · rw [abs_mul, abs_of_nonneg ht0Impl]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht1Impl).trans hdrop

end GridTensorNetworks.AlgImpl

end ArithmeticProofFramework
