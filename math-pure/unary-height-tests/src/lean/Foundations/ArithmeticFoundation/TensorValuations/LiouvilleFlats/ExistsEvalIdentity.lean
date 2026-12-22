-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.Hgauge
public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.AccCondition

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

namespace IntegralPushTheory

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem integral_in_proof_exists_eval_identity (B : Fin j → (MvPolynomialMatrix (2 * m * h) → Fin k → Q) → ℚ)
    (z : TendstoFinsetSumCondition m → Fin j → (MvPolynomialMatrix (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    integralInProof (X := fun _ _ => _) (fun i => pushExistsTop q (B i)) z =
      integralInProof (X := fun _ _ => Fin k → Q) B (fun e i => (z (elimCenterInvariant (existsTop e)) i).1 e) *
        tensorPower j (wittVectorMeasuredSystems m (Fin (h * k * q) → Q)) fun v i => (z v i).2 :=
  prod_mul_distrib

theorem witt_vector_identity_exists_eval_identity {A : Type} [DecidableEq A] (z : TendstoFinsetSumCondition m → Fin j → Bool → A) :
    tensorPower j (wittVectorMeasuredSystems m A) z = if ∀ e, (fun i => z (distBoundTargetPush m e false) i e) = fun i => z (distBoundTargetPush m e true) i e then 1
      else 0 := by
  simp only [tensorPower, wittVectorMeasuredSystems, logIdentity, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left fun e => h e i
  · obtain ⟨i, hi⟩ := not_forall.1 (mt forall_comm.1 h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem exists_eval_identity_integral {L : Fin 3 → (WeierstrassCurveSubmodule → Q) → ℚ} {e b : ℝ} (hL : ArithmeticCondition L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (TendstoFinsetSumCondition m → Fin j → (MvPolynomialMatrix (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ), ∀ z,
      |θ * tensorPower j (pushExistsTop q (evalIdentityCutAndInteriorCoordinates (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ comapBoundZeroLeOneLe (2 * m * h) k j A A',
        (integralInProof (X := fun _ _ => _) (fun i => pushExistsTop q (elimEqMatrix L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, hZImpl⟩ := power_series_expand L hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if tensorPower j (wittVectorMeasuredSystems m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (elimCenterInvariant (existsTop e)) i).1 e else 0, fun z => ?_⟩
  have hz := hZImpl fun e i => (z (elimCenterInvariant (existsTop e)) i).1 e
  simp only [integral_identity_labelled_tensors j (pushExistsTop q _), integral_in_proof_exists_eval_identity, ← integral_identity_labelled_tensors]
  by_cases h1 : tensorPower j (wittVectorMeasuredSystems m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1
  · simpa only [h1, mul_one, ite_true] using hz
  · have h0 : tensorPower j (wittVectorMeasuredSystems m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 0 := by
      rw [witt_vector_identity_exists_eval_identity] at h1 ⊢
      exact ite_eq_right fun h => h1 (ite_eq_left h)
    refine le_trans ?_ ((abs_nonneg _).trans hz)
    simp [h0]

theorem sum_eq_m {g A A' M : ℕ} {τ : Fin j → GeneratorsCondition g k} (hτ : τ ∈ comapBoundZeroLeOneLe g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → BoundedGenerators g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, rangeIffComap (ω i) = M := by
  obtain ⟨-, hsum, h2, h1⟩ := mem_filter.1 hτ
  have coeffExistsEvalIdentity : ∑ i, ∑ s, (τ i s 0 : ℕ) + ∑ i, ∑ s, (τ i s 1 : ℕ) + ∑ i, ∑ s, (τ i s 2 : ℕ) = j * k * g ^ 2 := by
    simp only [Fin.sum_univ_three] at hsum
    simp only [← sum_add_distrib, hsum, sum_const, card_univ, card_eq_pow_hgauge, smul_eq_mul, Fintype.card_fin]
    ring
  obtain ⟨μ, hμ, hM'⟩ := sum_eq_m_acc_condition (M := M) (fun p : Fin j × LamDenseIsDenseLamData g => (τ p.1 p.2 0 : ℕ))
    (by rw [Fintype.sum_prod_type]; dsimp only; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), (hμ (i, s)).trans_lt (τ i s 0).2⟩), fun s => hμ (i, s)⟩,
    fun _ => rfl, ?_⟩
  rw [← hM', Fintype.sum_prod_type]
  rfl

theorem exp_bound_exists_eval_identity (g k j A A' : ℕ) : (#(comapBoundZeroLeOneLe g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  have : #(comapBoundZeroLeOneLe g k j A A') ≤ (k + 1) ^ (3 * g ^ 2 * j) := (card_le_univ _).trans_eq (by simp [← pow_mul])
  refine le_trans (by exact_mod_cast this : _ ≤ ((k : ℝ) + 1) ^ (3 * g ^ 2 * j)) (le_of_eq ?_)
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (k + 1) ^ (3 * g ^ 2 * j)), Real.log_pow]
  congr 1
  push_cast
  ring

theorem eval_identity_identity_exists_eval_identity {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (x : MvPolynomialMatrix g → A) : evalIdentityCutAndInteriorCoordinates g B (fun e => f (x e)) = evalIdentityCutAndInteriorCoordinates g A x := by
  simp only [evalIdentityCutAndInteriorCoordinates, hf.eq_iff]

theorem exists_eval_identity_liouville_flats [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (MvPolynomialMatrix (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (MvPolynomialMatrix (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, tensorPower n (srcStrictBound m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        tensorPower j (pushExistsTop q (evalIdentityCutAndInteriorCoordinates (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r, hr⟩ := exists_top_gt (Q := Fin ϱ → Q) (a := 2 * m) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty ((Fin n → Fin (ϱ * q) → Q) ↪ (Fin j → Fin (h * (k * ϱ) * q) → Q)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    refine Nat.pow_le_pow_right Fintype.card_pos ((Nat.mul_le_mul_left _ hn).trans_eq ?_)
    ring
  refine ⟨fun w i => (fun e => f (r e (fun t => (w t).1 (existsTop e)) i), fun b => φ (fun t => (w t).2 b) i),
    fun x => ?_⟩
  have hsrc : tensorPower n (srcStrictBound m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
      tensorPower n (evalIdentityCutAndInteriorCoordinates (2 * m) (Fin ϱ → Q)) (fun e t => (x (elimCenterInvariant e) t).1 e) *
        tensorPower n (wittVectorMeasuredSystems m (Fin (ϱ * q) → Q)) fun v t => (x v t).2 := prod_mul_distrib
  rw [hsrc, integral_identity_labelled_tensors j, integral_in_proof_exists_eval_identity, hr, witt_vector_identity_exists_eval_identity, witt_vector_identity_exists_eval_identity]
  congr 1
  · exact prod_congr rfl fun i _ => (eval_identity_identity_exists_eval_identity f.injective _).symm
  · exact if_congr (forall_congr' fun e => φ.injective.eq_iff.symm) rfl rfl

end IntegralPushTheory

end ArithmeticProofFramework
