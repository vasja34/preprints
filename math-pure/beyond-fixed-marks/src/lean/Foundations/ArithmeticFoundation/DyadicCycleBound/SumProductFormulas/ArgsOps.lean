-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.PowerEstimates
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.SubmoduleGt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
set_option maxRecDepth 8000
variable {l a n cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankConditionVal k ↪ Fin a) (cd : 𝓜.intermediateFieldFinInf → Fin cardFactorial → F)
abbrev CoeffConstantZeroCondition (cardFactorial l a n : ℕ) := Fin cardFactorial ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def toExtArgsOps (cardFactorialSumProductFormulas : Fin cardFactorial → F) (sh : Fin a × Fin l → F) (u : Fin a → SubmoduleIdealMvPowerSeries l) : SubmoduleAddMonoidAlgebraFrame :=
  ∏ k, if cardFactorialSumProductFormulas = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def ElimZeroCondition {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma elim_identity_args_ops {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0) (t : J → Option A)
    (v : J → V) : ElimZeroCondition (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  simp only [ElimZeroCondition, Option.forall, Option.elim_none, Option.elim_some, ← hc, c.injective.eq_iff]
  refine ⟨fun h => ⟨fun i => if h : ∃ j, t j = some i then v h.choose else 0,
    fun i hi => dif_neg (not_exists.2 hi), fun j => ?_⟩, fun ⟨w, _, h⟩ => ?_⟩
  · rcases ht : t j with _ | i
    · exact (h.2 j).1 ht
    · have : ∃ j, t j = some i := ⟨j, ht⟩
      rw [Option.elim_some, dif_pos this]
      exact (h.2 j).2 _ (ht.trans this.choose_spec.symm)
  · simp only [h]
    exact ⟨⟨fun _ => trivial, fun j e => by rw [← e]; rfl⟩, fun j => ⟨fun e => by rw [e]; rfl, fun j' e => by rw [e]⟩⟩

variable {matrixSubmoduleZModCastSuccVal subArithmeticAction : Type} [Fintype matrixSubmoduleZModCastSuccVal] [Fintype subArithmeticAction]
def subringArgsOps (morSubalgebraEndGt : matrixSubmoduleZModCastSuccVal → CoeffConstantZeroCondition cardFactorial l a n → F) (totalDegreeIffEval : subArithmeticAction → Fin n → F) (w : subArithmeticAction → SubmoduleIdealMvPowerSeries l) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ u : matrixSubmoduleZModCastSuccVal × Fin a → SubmoduleIdealMvPowerSeries l, adjoinEqTop (ElimZeroCondition (Sum.elim (fun j k => morSubalgebraEndGt j.1 (.inr (.inr (j.2, k)))) totalDegreeIffEval) (Sum.elim u w)) *
    ∏ j, toExtArgsOps e cd (fun k => morSubalgebraEndGt j (.inl k)) (fun k => morSubalgebraEndGt j (.inr (.inl k))) fun r => u (j, r)

private lemma submodule_gt_to_ext_args_ops [Val] {ι : Type} {s : ℕ} (h : ∀ k, SubmoduleBinaryPolynomial s (𝓜.base k)) (cardFactorialSumProductFormulas : Fin cardFactorial → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BinaryVector l → ι) :
    HasSubmoduleBound (card 𝓜.intermediateFieldFinInf + (card 𝓜.intermediateFieldFinInf * (5 * cardFactorial + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.intermediateFieldFinInf * (10 * s))))) fun x =>
      toExtArgsOps e cd (fun k => x (cardFactorialSumProductFormulas k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have hCardIdentityArgsOps := SubmoduleCard.submodule_card_power_estimates (g := fun (x : ι → F) k => adjoinEqTop ((fun i => x (cardFactorialSumProductFormulas i)) = cd k)) fun k => submodule_gt_card_factorial cardFactorialSumProductFormulas (cd k)
  have args := SubmoduleCard.product_submodules fun r => submodule_gt_add_submodule_gt (ι := ι ⊕ 𝓜.intermediateFieldFinInf) (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := submodule_gt_prod fun k => act_out_matrix ((ι ⊕ 𝓜.intermediateFieldFinInf) ⊕ Fin a × BinaryVector l) _ _ _ (CompCondition.exists_arithmetic_abelian_heights (.inl (.inr k)))
    (submodule_gt_ring (h k) fun p => .inr (e k p.1, p.2))
  refine (hCardIdentityArgsOps.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [toExtArgsOps, Sum.elim_inl, Sum.elim_inr, p_iff]

private lemma submodule_gt_to_ext [Val] {ι : Type} {s q : ℕ} (h : ∀ k, SubmoduleBinaryPolynomial s (𝓜.base k)) (cardFactorialSumProductFormulas : Fin cardFactorial → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → BinaryVector l → ι) (h2 : card 𝓜.intermediateFieldFinInf + cardFactorial ≤ q) (h3 : a + 999 ≤ q)
    (h3Impl : 1000 ≤ q) (h4 : l ≤ q) (h6Impl : 2 ^ l ≤ s) : HasSubmoduleBound (s * q ^ 25) fun x =>
      toExtArgsOps e cd (fun k => x (cardFactorialSumProductFormulas k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  refine submodule_in_proof_arg_comp (submodule_gt_to_ext_args_ops e cd h cardFactorialSumProductFormulas sh u) ?_
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  have hk : 5 * cardFactorial + 1 ≤ q ^ 2 := by nlinarith
  have hCardIdentityArgsOps : card 𝓜.intermediateFieldFinInf + card 𝓜.intermediateFieldFinInf * (5 * cardFactorial + 1) ≤ s * q ^ 5 :=
    le_trans (le_trans (by pb) (pow_bound_in_proof_inst_fintype_priority (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  rw [← add_assoc]
  generalize 2 ^ l = L at *
  nb

private lemma submodule_gt_subring [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, SubmoduleBinaryPolynomial s (𝓜.base k))
    (morSubalgebraEndGt : matrixSubmoduleZModCastSuccVal → CoeffConstantZeroCondition cardFactorial l a n → ι) (totalDegreeIffEval : subArithmeticAction → Fin n → ι) (w : subArithmeticAction → BinaryVector l → ι) (hi : card matrixSubmoduleZModCastSuccVal ≤ N) (ho : card subArithmeticAction ≤ N)
    (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2) (h2 : card 𝓜.intermediateFieldFinInf + cardFactorial ≤ q) (h3 : a + 999 ≤ q)
    (h3Impl : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l) (h6Impl : 2 ^ l ≤ s) : HasSubmoduleBound (N * (s * q ^ 50)) fun x =>
      subringArgsOps e cd (fun j k => x (morSubalgebraEndGt j k)) (fun j k => x (totalDegreeIffEval j k)) fun j k => x (w j k) := by
  have rangeBiUnion : card (Option (matrixSubmoduleZModCastSuccVal × Fin a ⊕ subArithmeticAction)) ≤ N * (a + 2) := by simp; nlinarith
  have cons := cons_mv_polynomial (ι ⊕ (matrixSubmoduleZModCastSuccVal × Fin a) × BinaryVector l) _ (Fin n) (BinaryVector l) σ
    (fun x j => j.elim 0 (Sum.elim (fun j k => x (.inl (morSubalgebraEndGt j.1 (.inr (.inr (j.2, k)))))) fun j k => x (.inl (totalDegreeIffEval j k))))
    (fun x j => j.elim 0 (Sum.elim (fun j p => x (.inr (j, p))) fun j p => x (.inl (w j p)))) (rangeBiUnion.trans hσ)
    (by rintro (_ | _ | _) _; exacts [CompCondition.const _, CompCondition.exists_arithmetic_abelian_heights _, CompCondition.exists_arithmetic_abelian_heights _])
    (by rintro (_ | _ | _) _; exacts [CompCondition.const _, CompCondition.exists_arithmetic_abelian_heights _, CompCondition.exists_arithmetic_abelian_heights _])
  have hInlIdentityArgsOps := submodule_gt_prod fun j => submodule_gt_to_ext (ι := ι ⊕ (matrixSubmoduleZModCastSuccVal × Fin a) × BinaryVector l) e cd h (fun k => .inl (morSubalgebraEndGt j (.inl k)))
    (fun k => .inl (morSubalgebraEndGt j (.inr (.inl k)))) (fun r p => .inr ((j, r), p)) h2 h3 h3Impl h4 h6Impl
  refine (submodule_card (cons.mul hInlIdentityArgsOps)).mono ?_ fun x => by rw [subringArgsOps, ← sum_identity_tactic_sign_type]; rfl
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  generalize 2 ^ l = L at *
  have hLeReflIdentityArgsOps := le_refl (s * q ^ 25)
  calc _ ≤ N * a * L + (1000 * (N * (a + 2)) * (n + L + 1) * (σ + 1) ^ 2 + N * (s * q ^ 25)) := by gcongr
    _ = N * (a * L + (1000 * (a + 2) * (n + L + 1) * (σ + 1) ^ 2 + s * q ^ 25)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nb)

private lemma to_ext_identity_args_ops (hc : cd.Injective) (cardFactorialSumProductFormulas sh u) :
    toExtArgsOps e cd cardFactorialSumProductFormulas sh u = 1 ∨ ∃ k x, toExtArgsOps e cd cardFactorialSumProductFormulas sh u = 𝓜.base k x := by
  by_cases h : ∃ k, cardFactorialSumProductFormulas = cd k
  · obtain ⟨k, rfl⟩ := h
    exact .inr ⟨k, _, by simp only [toExtArgsOps, hc.eq_iff, Fintype.prod_ite_eq]; rfl⟩
  · exact .inl (prod_eq_one fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩)

private lemma subring_in_proof_args_ops {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, CoeffSupportCondition lo hi (𝓜.base k x)) (morSubalgebraEndGt : matrixSubmoduleZModCastSuccVal → CoeffConstantZeroCondition cardFactorial l a n → F)
    (totalDegreeIffEval : subArithmeticAction → Fin n → F) (w : subArithmeticAction → SubmoduleIdealMvPowerSeries l) : CoeffSupportCondition lo hi (subringArgsOps e cd morSubalgebraEndGt totalDegreeIffEval w) := by
  refine CoeffSupportCondition.mpr_in_proof fun u _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (CoeffSupportCondition.inl_mem_inr fun j _ => ?_)
  rcases to_ext_identity_args_ops e cd hc _ _ _ with h1 | ⟨k, x, h1⟩ <;> rw [h1]
  exacts [SignTypeExactsCondition.ack_membership.ep_impl, h k x]

private lemma subring_le_card_args_ops {D finsuppAntidiagIffDegree : ℕ} (hc : cd.Injective) (h : ∀ k x, idealEqLog D (𝓜.base k x) ≤ 2 ^ finsuppAntidiagIffDegree)
    (morSubalgebraEndGt : matrixSubmoduleZModCastSuccVal → CoeffConstantZeroCondition cardFactorial l a n → F) (totalDegreeIffEval : subArithmeticAction → Fin n → F) (w : subArithmeticAction → SubmoduleIdealMvPowerSeries l) :
    idealEqLog D (subringArgsOps e cd morSubalgebraEndGt totalDegreeIffEval w) ≤ 2 ^ (card matrixSubmoduleZModCastSuccVal * (a * 2 ^ l + finsuppAntidiagIffDegree)) := by
  have hToExtIdentitySumProductFormulas : ∀ cardFactorialSumProductFormulas sh u, idealEqLog D (toExtArgsOps e cd cardFactorialSumProductFormulas sh u) ≤ 2 ^ finsuppAntidiagIffDegree := fun cardFactorialSumProductFormulas sh u => by
    rcases to_ext_identity_args_ops e cd hc cardFactorialSumProductFormulas sh u with h1 | ⟨k, x, h1⟩ <;> rw [h1]
    exacts [one_identity_add_monoid_algebra_sign_type.trans_le (one_le_pow₀ one_le_two), h k x]
  have term : ∀ (p : Prop) (f : matrixSubmoduleZModCastSuccVal → SubmoduleAddMonoidAlgebraFrame), (∀ j, idealEqLog D (f j) ≤ 2 ^ finsuppAntidiagIffDegree) →
      idealEqLog D (adjoinEqTop p * ∏ j, f j) ≤ 2 ^ (card matrixSubmoduleZModCastSuccVal * finsuppAntidiagIffDegree) := fun p f hf =>
    calc _ ≤ idealEqLog D (adjoinEqTop p) * idealEqLog D (∏ j, f j) := mul_le_card
      _ ≤ 1 * ∏ _j : matrixSubmoduleZModCastSuccVal, (2 : ℝ) ^ finsuppAntidiagIffDegree := mul_le_mul (one_bound_add_monoid_algebra_sign_type p)
          ((prod_bound _ _).trans (prod_le_prod₀ (fun j _ => value_nonneg _ _) fun j _ => hf j))
          (value_nonneg _ _) zero_le_one
      _ = _ := by simp [← pow_mul, mul_comm]
  refine (sum_bound_sum_product_formulas _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ => term _ _ fun j => hToExtIdentitySumProductFormulas _ _ _).trans_eq ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← pow_mul]
  push_cast
  rw [← pow_add]
  congr 1
  ring

private lemma one_identity_args_ops (h0 : ∀ k, cd k ≠ 0) : subringArgsOps e cd (0 : matrixSubmoduleZModCastSuccVal → CoeffConstantZeroCondition cardFactorial l a n → F) (0 : subArithmeticAction → Fin n → F) 0 = 1 := by
  have hToExtIdentityArgsOps : ∀ sh u, toExtArgsOps e cd (fun _ => 0) sh u = 1 := fun sh u =>
    prod_eq_one fun k _ => ite_eq_right fun hk => h0 k hk.symm
  have zeroLocusGt : ∀ u : matrixSubmoduleZModCastSuccVal × Fin a → SubmoduleIdealMvPowerSeries l, ElimZeroCondition (Sum.elim (fun (_ : matrixSubmoduleZModCastSuccVal × Fin a) (_ : Fin n) => (0 : F)) (0 : subArithmeticAction → Fin n → F))
      (Sum.elim u (0 : subArithmeticAction → SubmoduleIdealMvPowerSeries l)) ↔ u = 0 := fun u => by
    refine ⟨fun H => funext fun j => H (some (.inl j)) none rfl, ?_⟩
    rintro rfl (_ | _ | _) (_ | _ | _) - <;> rfl
  simp only [subringArgsOps, Pi.zero_apply, hToExtIdentityArgsOps, zeroLocusGt]
  exact (sum_identity_bool 0 _).trans prod_const_one

variable (J M γ : ℕ)
abbrev LstCardFactorialArgsOps := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev LstCardFactorial := Σ p : LstCardFactorialArgsOps J M, Fin (2 ^ p.1.1 * 1)
abbrev Lst (cardFactorial l a : ℕ) := LstCardFactorialArgsOps J M × Bool × Fin (2 ^ J * γ + 1) × CoeffConstantZeroCondition cardFactorial l a J
end
noncomputable section
variable {l a cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankConditionVal k ↪ Fin (a + 1)) (cd : 𝓜.intermediateFieldFinInf → Fin cardFactorial → F) (J M γ : ℕ)
def submoduleArgsOps (x : Lst J M γ cardFactorial l (a + 1) ⊕ LstCardFactorial J M × BinaryVector l → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∏ p : LstCardFactorialArgsOps J M, subringArgsOps e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_eq_pow_args_ops (h : J ≤ M) (t : ℕ) : ∑ p : LstCardFactorialArgsOps J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  have cls : ∀ j : Fin (J + 1), ∑ _p : Fin (2 ^ (M - j)), 2 ^ j.1 * t = 2 ^ M * t := fun j => by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [Fintype.sum_sigma, cls]
  simp [mul_assoc]
lemma card_eq_pow_args_ops (h : J ≤ M) : card (LstCardFactorial J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin, mul_one] using sum_eq_pow_args_ops h 1
lemma card_le_card_factorial (h : J ≤ M) :
    card (Lst J M γ cardFactorial l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (cardFactorial + a * (l + J)) := by
  have maximal_ideal_eq_log : card (LstCardFactorialArgsOps J M) ≤ card (LstCardFactorial J M) :=
    Fintype.card_le_of_injective (fun p => ⟨p, 0, by positivity⟩) fun _ _ h => congrArg Sigma.fst h
  rw [Fintype.card_prod, mul_assoc _ (2 * _), ← card_eq_pow_args_ops h]
  exact Nat.mul_le_mul maximal_ideal_eq_log (by simp [mul_assoc, mul_add a])
lemma submodule_eq_one_args_ops (h0 : ∀ k, cd k ≠ 0) : submoduleArgsOps e cd J M γ 0 = 1 := prod_eq_one fun p _ => one_identity_args_ops e cd h0
theorem submodule_in_proof_args_ops [Val] {s q : ℕ} (h : ∀ k, SubmoduleBinaryPolynomial s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ) (h1 : 2 ^ J * γ ≤ 2 ^ l)
    (h2 : card 𝓜.intermediateFieldFinInf + cardFactorial ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q) (h5 : J ≤ l) (h6Impl : 2 ^ l ≤ s) :
    HasSubmoduleBound ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (submoduleArgsOps e cd J M γ) := by
  have : Nonempty (Lst J M γ cardFactorial l (a + 1) ⊕ LstCardFactorial J M × BinaryVector l) :=
    ⟨.inr (⟨⟨0, 0, by positivity⟩, 0, by positivity⟩, 0)⟩
  have hJImpl : J ≤ 2 ^ l := h5.trans Nat.lt_two_pow_self.le
  have log_bound : ∀ p : LstCardFactorialArgsOps J M, 2 ^ p.1.1 * γ * (a + 1 + 2) ≤ 2 ^ (l + q) := fun p => by
    have := Nat.mul_le_mul_right γ (sub_in_proof_enc_le_add_left (by omega : p.1.1 ≤ J))
    have := Nat.lt_two_pow_self (n := q)
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine submodule_in_proof_arg_comp (HasSubmoduleBound.prod_mem_card fun p : LstCardFactorialArgsOps J M => submodule_gt_subring e cd h (N := 2 ^ p.1.1 * γ) _ _ _ (by simp) (by simpa)
    (Nat.mul_pos (by positivity) hγ) (log_bound p) (by nlinarith) h2 (by omega) (by omega) h4 hJImpl h6Impl) ?_
  simp only [mul_assoc (2 ^ _) γ, sum_eq_pow_args_ops hM, mul_assoc _ γ, le_refl]
theorem submodule_bound_args_ops {D finsuppAntidiagIffDegree lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, idealEqLog D (𝓜.base k x) ≤ 2 ^ finsuppAntidiagIffDegree ∧ CoeffSupportCondition lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) : idealEqLog D (submoduleArgsOps e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + finsuppAntidiagIffDegree)) ∧
      CoeffSupportCondition lo hi (submoduleArgsOps e cd J M γ x) := by
  refine ⟨(prod_bound _ _).trans ?_, CoeffSupportCondition.inl_mem_inr fun p _ => subring_in_proof_args_ops e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => value_nonneg _ _) fun p _ => subring_le_card_args_ops e cd hc (fun k x => (h k x).1) _ _ _).trans_eq ?_
  simp only [prod_pow_eq_pow_sum, Fintype.card_fin, mul_assoc (2 ^ _) γ, sum_eq_pow_args_ops hM, mul_assoc _ γ]

end
end ArithmeticProofFramework.DyadicCycleBound
