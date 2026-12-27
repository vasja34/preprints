-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IntegralFlatTheory
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι] [DecidableEq ι]

def flatCondSuccCondition (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def flatPadicTensorValuations {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) : ℚ :=
  sumMemSubmodule (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem flat_identity_cond_succ_condition (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    flatPadicTensorValuations B (fun s k => ⟨w k, x s k⟩) = B w x :=
  sum_identity_sum_apply_gt (W := fun _ s => Fin n → X s) B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem or_iff_not_imp_left_sigma_gt (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, flatPadicTensorValuations B z = 0) ∧ ∀ a : ι → (∀ s, X s) → ℚ, tensorPower n (sumMemSubmodule (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => by_contra fun h => hz ?_, fun a => by_contra fun h => hz ?_⟩
  · obtain ⟨w, x, hx⟩ := exists_sum_identity_sum_apply h
    refine ⟨w, fun s k => (z s k).2, funext fun s => funext fun k => ?_⟩
    rw [← show (z s k).1 = w k from congrFun (congrArg Sigma.fst (congrFun hx s)) k]
  · choose w x hx using fun k => exists_sum_identity_sum_apply (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (hx k) s⟩

omit [∀ s, Fintype (X s)] in
theorem prod_congr_in_proof (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    tensorPower n (sumMemSubmodule (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = flatCondSuccCondition a w x :=
  prod_congr rfl fun k _ => sum_identity_sum_apply_gt (W := fun _ => X) a (w k) fun s => x s k

omit [Nonempty P] in
theorem polynomial_le_log_cond_succ_condition {Q : Type} (F : TensorValuation Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (p : P → Q) {s : ℝ}
    (hB : ∀ w, B w ≠ 0 → F.val (labelledTensor (B w) p) ≤ s) (h0 : flatPadicTensorValuations B ≠ 0) :
    F.val (labelledTensor (flatPadicTensorValuations B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := by
    by_contra hs
    obtain rfl : B = 0 := funext fun w => by_contra fun hw => hs ((F.value_nonneg_labelled_tensor _).trans (hB w hw))
    exact h0 (funext fun z => by simp [flatPadicTensorValuations, sumMemSubmodule])
  have h := F.log_bound_comap_submodule (W := fun _ s => Fin n → X s) B p hs fun w => by
    by_cases hw : B w = 0
    · rwa [hw, F.zero]
    · exact hB w hw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  refine (F.finrank_bound (IsRationalTensorRestriction.sub' (S := flatPadicTensorValuations B) ?_ fun _ => ?_) p).trans h
  · exact fun _ z => ⟨fun k => (z k).1, fun k => (z k).2⟩
  · rfl

def CondSuccCondition (F : Flat) (p : P → EuclideanPlane) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧ (B ≠ 0 → F.val (labelledTensor B p) ≤ s)

theorem flat_vleft_cond_succ_condition {F : Flat} {p : P → EuclideanPlane} {a : ι → (∀ s, X s) → ℚ} {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ}
    {N : ℚ} {E s : ℝ} (h : ∀ w, CondSuccCondition F p (flatCondSuccCondition a w) (B w) N E s) :
    CondSuccCondition F p (tensorPower n (sumMemSubmodule (X := fun _ => X) a)) (flatPadicTensorValuations B) N E
      (s + Flat.vleft p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · exact Integral.sum_mem_submodule (W := fun _ s => Fin n → X s) (fun w => (h w).1) _
  · obtain ⟨w, x, rfl⟩ | ⟨hz, -⟩ := or_iff_not_imp_left_sigma_gt z
    · rw [flat_identity_cond_succ_condition]; exact (h w).2.1 x
    · rw [hz, Rat.cast_zero, abs_zero]; exact (Real.exp_pos E).le
  · obtain ⟨w, x, rfl⟩ | ⟨hz, hz'⟩ := or_iff_not_imp_left_sigma_gt z
    · rw [flat_identity_cond_succ_condition, prod_congr_in_proof]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [hz, hz']⟩
  · rw [← F.vleft_identity]
    exact polynomial_le_log_cond_succ_condition F.toTensorValuation B p (fun w => (h w).2.2.2) h0

theorem polynomial_in_proof_cond_succ_condition {F : Flat} (hF : F.IsPositivelyHomogeneous) (p : P → EuclideanPlane) (a : ι → (∀ s, X s) → ℚ) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (valuationAlgebraMapConvexHullLeSum : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι, ∃ B, CondSuccCondition F p (flatCondSuccCondition a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (hmodImpl : ∀ n > 0, ∀ (w : Fin n → ι) z, |(flatCondSuccCondition a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.HasSAdicApproximations (labelledTensor (sumMemSubmodule (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.vleft p * Real.log (Fintype.card ι))) H c := by
  refine ((eventually_gt_atTop 0).mono fun n hn => ?_).frequently
  choose! B hB using valuationAlgebraMapConvexHullLeSum n hn
  refine ⟨b n, fun ℓ => flatPadicTensorValuations (B ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := flat_vleft_cond_succ_condition (hB ℓ hℓ)
    refine ⟨h1, h2, h3, fun h0 => (hF (labelledTensor (flatPadicTensorValuations (B ℓ)) p) t ht).trans_le ?_⟩
    exact (mul_le_mul_of_nonneg_left (h4 h0) ht).trans_eq (by ring)
  · obtain ⟨w, x, rfl⟩ | ⟨-, hz⟩ := or_iff_not_imp_left_sigma_gt (X := X) (ι := ι) z
    · exact (prod_congr_in_proof a w x).symm ▸ hmodImpl n hn w x
    · rw [show tensorPower n _ z = 0 from hz a, Rat.cast_zero, abs_zero, zero_mul]
      positivity

end ArithmeticProofFramework.FlatRealization.IntegralFlatTheory
