-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.Matrix
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.ComapSubmodule

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]



theorem a_le_b_ite_apply_res {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun m : ℕ => Real.log (n + 1) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg (by simp; positivity)) m.cast_nonneg)
      ?_ (by simpa using hl.add hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast
    linarith
  refine ge_of_tendsto (x := atTop) (f := fun m : ℕ => b + C * (Real.log ((m * n : ℕ) + 1) / m))
    (by simpa using (h1.const_mul C).const_add b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left ((h m hm).trans_eq ?_) hm'
  field_simp

namespace GNonnegMonoGNonnegData
variable (φ : GNonnegMonoGNonnegData V)

theorem value_eq_zero_ite_apply_res (T : (∀ v, X v) → ℚ) : φ.val (tensorPower 0 T) = 0 := by
  have one {Y : V → Type} (U : (∀ v, Y v) → ℚ) : tensorPower 0 U ≠ 0 := fun h => by
    simpa [tensorPower] using congrFun h fun _ i => i.elim0
  have res {Y Z : V → Type} [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] (U : (∀ v, Y v) → ℚ) (W : (∀ v, Z v) → ℚ) :
      φ.val (tensorPower 0 U) ≤ φ.val (tensorPower 0 W) :=
    φ.mono (not_forall_prod_eq_zero (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [tensorPower]) (by simp)) (one U)
  have h := φ.pow 0 (one T)
  rw [Nat.cast_zero, zero_mul] at h
  exact le_antisymm ((res _ _).trans_eq h) (h.ge.trans (res _ _))

theorem mul_bound_in_proof_ite_apply_res {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (h : zMemRange c T n τ ≠ 0) : φ.val (zMemRange c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (fin_prod_fin_equiv_in_proof_matrix c T n τ) h).trans_eq ?_
  rcases n with _ | n
  · simp [value_eq_zero_ite_apply_res]
  · refine φ.pow _ ?_
    rintro rfl
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    exact value_ne_zero_matrix hz (by simp [tensorPower])

def LogConditionIteApplyRes (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, zMemRange (fun _ a => a) T n τ ≠ 0 →
    φ.val (zMemRange (fun _ a => a) T n τ) + gNonneg wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem LogConditionIteApplyRes.add_le_card_ite_apply_res (h : φ.LogConditionIteApplyRes T wt s C)
    (hR : PolynomialCondition R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  set U : (∀ v, X v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ := fun τ =>
    if w ≤ gNonneg wt fun v a => τ v a then zMemRange (fun _ a => a) T n fun v a => τ v a else 0 with hU
  have hsum (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then tensorPower n T z else 0 := by
    rw [sum_identity_matrix (c := fun _ a => a) U fun τ z hz => ?_]
    · have hz : ∀ v, logLeFinrank (fun a => a) (z v) = fun a => (finProdFinEquivInProof (fun _ a => a) z v a : ℕ) := fun _ => rfl
      simp only [hU, sum_identity_max_absolute_value (c := fun _ a => a) wt hz, ite_apply, ite_eq_left_eq _ T hz, Pi.zero_apply]
    · simp only [hU, ite_apply, value_eq_zero_matrix _ T hz, Pi.zero_apply, ite_self]
  obtain ⟨A, e, hA⟩ := hR.aeval_eq_range (U := ∑ τ, U τ) (fun z hz => by rw [hsum, ite_eq_left hz])
    fun z hz => by rw [hsum, ite_eq_right hz.not_ge]
  have h1 := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => ?_) (hA.lam_ne_zero h0)
  · rw [add_eq_card] at h1
    have h2 := φ.valueNonnegPolynomialLe hA h0
    linarith
  · simp only [hU] at hτ ⊢
    split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ

theorem LogConditionIteApplyRes.le (h : φ.LogConditionIteApplyRes T wt s C)
    (hR : PolynomialCondition R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) : φ.val R + w ≤ n * s := by
  refine a_le_b_ite_apply_res (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) (n := n) fun m _ => ?_
  have hm : PolynomialCondition (tensorPower m R) (fun _ => m * w) (tensorPower (m * n) T) fun z => ∑ v, ∑ k, wt v (z v k) := by
    have hp : PolynomialCondition (tensorPower m R) (fun _ => m * w) (tensorPower m (tensorPower n T)) fun z => ∑ j, ∑ v, ∑ i, wt v (z v j i) := by
      simpa using hR.finrank_eq_submodule m
    refine hp.rename (fun v => (matrixPadicTensorValuations (X v) m n).symm) (fun z => by rw [← matrix_identity_padic_tensor_valuations]; simp) fun z => ?_
    rw [sum_comm]
    exact (sum_congr rfl fun v _ => by rw [← matrix_eq_sum_matrix]; simp).le
  have := h.add_le_card_ite_apply_res hm (value_ne_zero_node_gt_add h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem add_distinct_ite_apply_res (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ zMemRange (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (zMemRange (fun _ a => a) T n τ) + gNonneg wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, h, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [div_le_iff₀' (by exact_mod_cast hn), mul_add, sum_identity_max_absolute_value wt (fin_prod_fin_equiv_eq hz), mul_sum]
  refine add_le_add (φ.mul_bound_in_proof_ite_apply_res h) (sum_le_sum fun v _ => ?_)
  calc ∑ i, wt v (z v i) ≤ ∑ _i : Fin n, ∑ a, |wt v a| := sum_le_sum fun i _ =>
        (le_abs_self _).trans (single_le_sum (f := fun a => |wt v a|) (fun _ _ => abs_nonneg _) (mem_univ _))
    _ = _ := by simp

theorem log_condition_ite_apply_res (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : φ.LogConditionIteApplyRes T wt (φ.sSupGNonnegSSup T wt) 0 := by
  intro n τ h
  rw [zero_mul, add_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    simpa [sum_identity_max_absolute_value wt (fin_prod_fin_equiv_eq hz)] using φ.mul_bound_in_proof_ite_apply_res h
  · exact (div_le_iff₀' (by exact_mod_cast hn)).1 (le_csSup (φ.add_distinct_ite_apply_res T wt) ⟨n, τ, hn, h, rfl⟩)

theorem add_le_mul_padic_tensor_valuations (hR : PolynomialCondition R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sSupGNonnegSSup T wt := (φ.log_condition_ite_apply_res T wt).le hR h0

theorem add_le_mul_ite_apply_res (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = tensorPower n T fun v => f v (x v)) (hR0Impl : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sSupGNonnegSSup T wt :=
  φ.add_le_mul_padic_tensor_valuations ((PolynomialCondition.refl_impl _ _).comap_submodule f p hR hR0Impl hw) h0

theorem s_bound_ite_apply_res (h0 : T ≠ 0) (h : ∀ n τ, zMemRange (fun _ a => a) T n τ ≠ 0 →
    φ.val (zMemRange (fun _ a => a) T n τ) + gNonneg wt τ ≤ n * s) : φ.sSupGNonnegSSup T wt ≤ s := by
  refine csSup_le ?_ ?_
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 (value_ne_zero_node_gt_add h0 1)
    refine ⟨_, 1, fun v => logLeFinrank (fun a => a) (z v), one_pos, fun hp => hz ?_, rfl⟩
    rw [← ite_eq_left_eq (fun _ a => a) T fun _ => rfl, hp]
  · rintro _ ⟨n, τ, hn, hp, rfl⟩
    exact (div_le_iff₀' (by exact_mod_cast hn)).2 (h n τ hp)

theorem _root_.ArithmeticProofFramework.FlatRealization.PolynomialCondition.z_mem_range {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ)
    {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {isUnitInProof : (∀ v, Y v) → ℝ} (h : PolynomialCondition (tensorPower n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U isUnitInProof) :
    PolynomialCondition (zMemRange c T n τ) (fun _ => gNonneg β τ) U isUnitInProof :=
  h.comap_submodule (fun _ a => a) (fun v a => logLeFinrank (c v) a = τ v) (fun _ => ite_eq_left_eq c T)
    (fun _ => value_eq_zero_matrix c T) fun _ hx => (sum_identity_max_absolute_value β hx).le

theorem LogConditionIteApplyRes.s_bound_ite_apply_res {φ : GNonnegMonoGNonnegData V} (h : φ.LogConditionIteApplyRes T wt s C) (h0 : T ≠ 0) : φ.sSupGNonnegSSup T wt ≤ s :=
  φ.s_bound_ite_apply_res h0 fun _ _ hp => h.le ((PolynomialCondition.refl_impl _ _).z_mem_range (fun _ a => a) wt) hp

end GNonnegMonoGNonnegData
end ArithmeticProofFramework.FlatRealization
