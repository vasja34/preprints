-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.GNonnegSSup
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]



section polynomialGNonneg
variable (F : TensorValuation P) (y : V → P)

theorem polynomial_in_proof_polynomial_g_nonneg {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V)
    (h0 : T ≠ 0) : F.val (labelledTensor (tensorKroneckerProduct T (equalityTensor (A := M) S)) y) =
      F.val (labelledTensor T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ y h0 (ne_iff_arbitrary S), F.log_card_label_space_geometry]

def polynomialGNonneg : GNonnegMonoGNonnegData V where
  val T := F.val (labelledTensor T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.value_nonneg_label_space_geometry _
  subalgebraBoundGNonnegSSup _ := F.is_empty_or_nonempty_zero_div_le (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.finrank_bound h0
  leAntisymmKerEq hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.infinite_place_le_log_height T y h h0
  valueNonnegPolynomialLe h _ := F.value_nonneg_polynomial_le h y
  unit := polynomial_in_proof_polynomial_g_nonneg F y

@[simp] theorem polynomial_g_nonneg_eq_polynomial (T : (∀ v, X v) → ℚ) : (polynomialGNonneg F y).val T = F.val (labelledTensor T y) := rfl
@[simp] theorem polynomial_g_nonneg_identity : (polynomialGNonneg F y).G = F.g y := rfl
@[simp] theorem polynomial_g_nonneg_identity_polynomial_g_nonneg (S : Finset V) : (polynomialGNonneg F y).g S = F.g fun v : S => y v := rfl
end polynomialGNonneg

namespace GNonnegMonoGNonnegData
variable (φ : GNonnegMonoGNonnegData V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem add_le_s_sup (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (h : zMemRange c T n τ ≠ 0) :
    φ.val (zMemRange c T n τ) + gNonneg β τ ≤ n * φ.sSupGNonnegSSup T fun v a => β v (c v a) :=
  φ.add_le_mul_padic_tensor_valuations ((PolynomialCondition.refl_impl _ _).z_mem_range c β) h

theorem s_sup_identity_polynomial_g_nonneg {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.sSupGNonnegSSup T 0 = φ.val T := by
  refine le_antisymm (φ.s_bound_ite_apply_res h0 fun n τ h => by simpa [gNonneg] using φ.mul_bound_in_proof_ite_apply_res h) ?_
  simpa using φ.add_le_mul_ite_apply_res (T := T) (wt := 0) (w := 0) (n := 1) (fun _ a _ => a) (fun _ _ => True)
    (fun _ _ => by simp [tensorPower]) (by simp) (by simp) h0

theorem s_sup_bound_max_absolute_value {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt maxAbsoluteValue : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, maxAbsoluteValue v (x v) + c) : φ.sSupGNonnegSSup T wt ≤ φ.sSupGNonnegSSup T maxAbsoluteValue + c := by
  refine φ.s_bound_ite_apply_res h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw : gNonneg wt τ ≤ gNonneg maxAbsoluteValue τ + n * c := by
    rw [sum_identity_max_absolute_value wt (fin_prod_fin_equiv_eq hz), sum_identity_max_absolute_value maxAbsoluteValue (fin_prod_fin_equiv_eq hz), sum_comm,
      sum_comm (s := univ) (t := univ) (f := fun v i => maxAbsoluteValue v (z v i))]
    refine (sum_le_sum fun i _ => h _ (prod_ne_zero_iff.1 (value_ne_zero_matrix hz) i (mem_univ i))).trans_eq ?_
    simp [sum_add_distrib]
  linarith [φ.add_le_s_sup (fun _ a => a) maxAbsoluteValue T n τ hp]

private theorem s_sup_bound_private {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (h : PolynomialCondition S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.sSupGNonnegSSup S ws ≤ φ.sSupGNonnegSSup T wt := by
  refine φ.s_bound_ite_apply_res h0 fun n τ hp => φ.add_le_mul_padic_tensor_valuations (PolynomialCondition.z_mem_range (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.finrank_eq_submodule n

theorem s_sup_bound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = applyTensorMaps (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.sSupGNonnegSSup S ws ≤ φ.sSupGNonnegSSup T wt :=
  φ.s_sup_bound_private (.log_identity_dyadic_cycle_approximation A h hw) h0

theorem s_sup_bound_polynomial {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}
    (h : CastRingHomCondition A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.sSupGNonnegSSup S ws ≤ φ.sSupGNonnegSSup T wt :=
  φ.s_sup_bound_private ⟨A, e, h, hw⟩ h0

theorem s_sup_bound_to_tensor_valuation {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.sSupGNonnegSSup S ws ≤ φ.sSupGNonnegSSup T wt :=
  φ.s_sup_bound_private ((PolynomialCondition.refl_impl _ _).comap_submodule f (fun _ _ => True) (fun x _ => h x) (by simp)
    fun _ _ => sum_le_sum fun _ _ => hw _ _) h0

theorem s_sup_bound_polynomial_g_nonneg {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.sSupGNonnegSSup (tensorKroneckerProduct S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.sSupGNonnegSSup S ws + φ.sSupGNonnegSSup T wt := by
  refine φ.s_bound_ite_apply_res (value_ne_zero_of_isomorphic hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := fin_prod_fin_equiv_eq hz
  set τ : ∀ v, X v → ℕ := fun v => logLeFinrank Prod.fst (z v)
  set τ' : ∀ v, Y v → ℕ := fun v => logLeFinrank Prod.snd (z v)
  have hsplit (x : ∀ v, Fin n → X v × Y v) (hx : ∀ v, logLeFinrank (fun a => a) (x v) = σ v) :
      zMemRange (fun _ a => a) (tensorKroneckerProduct S T) n σ x =
        zMemRange (fun _ a => a) S n τ (fun v i => (x v i).1) * zMemRange (fun _ a => a) T n τ' fun v i => (x v i).2 := by
    rw [ite_eq_left_eq _ _ hx, ite_eq_left_eq, ite_eq_left_eq]
    · exact prod_mul_distrib
    · exact fun v => key_sum_identity_eq Prod.snd ((hx v).trans (hσ v).symm)
    · exact fun v => key_sum_identity_eq Prod.fst ((hx v).trans (hσ v).symm)
  have hNeInProof := mul_ne_zero_iff.1 (hsplit z hσ ▸ hz)
  have h1 : zMemRange (fun _ a => a) S n τ ≠ 0 := Function.ne_iff.2 ⟨_, hNeInProof.1⟩
  have h2 : zMemRange (fun _ a => a) T n τ' ≠ 0 := Function.ne_iff.2 ⟨_, hNeInProof.2⟩
  have hres : MaxCondition (zMemRange (fun _ a => a) (tensorKroneckerProduct S T) n σ)
      (tensorKroneckerProduct (zMemRange (fun _ a => a) S n τ) (zMemRange (fun _ a => a) T n τ')) :=
    not_forall_prod_eq_zero (fun _ a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => logLeFinrank (fun a => a) a = σ v) hsplit
      fun _ => value_eq_zero_matrix _ _
  have hvImpl := (φ.mono hres hp).trans (φ.leAntisymmKerEq h1 h2)
  have hw : gNonneg (fun v a => ws v a.1 + wt v a.2) σ = gNonneg ws τ + gNonneg wt τ' := by
    rw [sum_identity_max_absolute_value _ hσ, sum_identity_max_absolute_value ws (fin_prod_fin_equiv_eq hNeInProof.1), sum_identity_max_absolute_value wt (fin_prod_fin_equiv_eq hNeInProof.2)]
    simp only [sum_add_distrib]
  linarith [φ.add_le_s_sup (fun _ a => a) ws S n τ h1, φ.add_le_s_sup (fun _ a => a) wt T n τ' h2]

theorem s_sup_identity_padic_tensor_valuations {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.sSupGNonnegSSup (tensorPower n T) (fun v a => ∑ i, wt v (a i)) = n * φ.sSupGNonnegSSup T wt := by
  refine le_antisymm (φ.s_bound_ite_apply_res (value_ne_zero_node_gt_add h0 n) fun m σ hp => ?_) ?_
  · rw [← mul_assoc, ← Nat.cast_mul]
    refine φ.add_le_mul_padic_tensor_valuations (PolynomialCondition.z_mem_range (fun _ a => a) _ ?_) hp
    exact (PolynomialCondition.refl_impl _ _).comap_submodule (fun v => matrixPadicTensorValuations (X v) m n) (fun _ _ => True) (fun z _ => (matrix_identity_padic_tensor_valuations T z).symm)
      (by simp) fun z _ => (sum_congr rfl fun v _ => (matrix_eq_sum_matrix (wt v) (z v)).symm).le
  · rcases n.eq_zero_or_pos with rfl | hn
    · have := φ.s_sup_identity_polynomial_g_nonneg (value_ne_zero_node_gt_add h0 0)
      rw [φ.value_eq_zero_ite_apply_res] at this
      simpa [Pi.zero_def] using this.ge
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← le_div_iff₀' hn']
    refine φ.s_bound_ite_apply_res h0 fun m τ hp => ?_
    rw [← mul_div_assoc, le_div_iff₀' hn', mul_add, ← φ.pow n hp]
    refine φ.add_le_mul_ite_apply_res (fun _ a j i => a i j) (fun v a => ∀ i, logLeFinrank (fun a => a) (a i) = τ v)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (value_ne_zero_node_gt_add hp n)
    · exact (prod_congr rfl fun i _ => ite_eq_left_eq _ T fun v => hx v i).trans prod_comm
    · obtain ⟨i, hi⟩ := not_forall.1 (hx <| forall_comm.1 ·)
      exact prod_eq_zero (mem_univ i) (value_eq_zero_matrix _ T hi)
    · refine le_of_eq ?_
      calc (n : ℝ) * gNonneg wt τ = ∑ _i : Fin n, gNonneg wt τ := by simp
        _ = ∑ i, ∑ v, ∑ j, wt v (x v i j) := sum_congr rfl fun i _ => sum_identity_max_absolute_value wt fun v => hx v i
        _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem s_sup_bound_g_nonneg_mono_g_nonneg_data (ψ : GNonnegMonoGNonnegData V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, zMemRange (fun _ a => a) T n τ ≠ 0 →
      φ.val (zMemRange (fun _ a => a) T n τ) ≤ ψ.val (zMemRange (fun _ a => a) T n τ)) :
    φ.sSupGNonnegSSup T wt ≤ ψ.sSupGNonnegSSup T wt :=
  φ.s_bound_ite_apply_res h0 fun n τ hp => by linarith [h n τ hp, ψ.add_le_s_sup (fun _ a => a) wt T n τ hp]

private theorem s_sup_bound_padic_tensor_valuations {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u : Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.sSupGNonnegSSup (integralInProof fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.sSupGNonnegSSup (T (u i)) wt := by
  induction n with
  | zero =>
    have h0 : (integralInProof fun i => T (u i)) ≠ 0 := integral_ne_zero hu
    have h1 : (integralInProof fun i => T (u i)) = tensorPower 0 (0 : (∀ v, X v) → ℚ) := funext fun _ => by simp [integralInProof, tensorPower]
    have h2 := φ.s_sup_identity_polynomial_g_nonneg h0
    rw [h1, φ.value_eq_zero_ite_apply_res] at h2
    simpa [h1, Pi.zero_def] using h2.le
  | succ n ih =>
    have ht : ∀ i : Fin n, T (u i.succ) ≠ 0 := fun i => hu _
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ ((φ.s_sup_bound_polynomial_g_nonneg (hu 0) (integral_ne_zero ht) wt _).trans (add_le_add_right (ih _ ht) _))
    exact φ.s_sup_bound_to_tensor_valuation (fun _ a => (a 0, fun i => a i.succ)) (fun x => Fin.prod_univ_succ _) (integral_ne_zero hu)
      fun v a => (Fin.sum_univ_succ _).le

private theorem add_le_s_sup_polynomial_g_nonneg {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      zMemRange (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + gNonneg wt τ ≤ ∑ i, φ.sSupGNonnegSSup (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, logLeFinrank (fun a => a) (z v) = τ v then integralInProof (fun i => T (u i)) z else 0,
    funext fun z => ?_, fun u hu => ?_⟩
  · rw [Finset.sum_apply]
    split_ifs with hz
    · simp only [ite_eq_left_eq _ _ hz, tensorPower, integralInProof, Finset.sum_apply, Fintype.prod_sum]
    · simp [value_eq_zero_matrix _ _ hz]
  · have hT (i : Fin n) : T (u i) ≠ 0 := fun h => hu <| funext fun z => by
      simp [integralInProof, prod_eq_zero (f := fun i => T (u i) fun v => z v i) (mem_univ i) (congrFun h _)]
    refine ⟨hT, le_trans ?_ (φ.s_sup_bound_padic_tensor_valuations T wt u hT)⟩
    rw [← one_mul (φ.sSupGNonnegSSup _ _), ← Nat.cast_one (R := ℝ)]
    exact φ.add_le_mul_ite_apply_res (fun _ a _ => a) (fun v a => logLeFinrank (fun a => a) a = τ v)
      (fun x hx => by simp [tensorPower, hx]) (fun x hx => ite_eq_right hx)
      (fun x hx => by simp [sum_identity_max_absolute_value wt hx]) hu

theorem s_sup_le_log_polynomial_g_nonneg {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.sSupGNonnegSSup (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.sSupGNonnegSSup (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  classical
  refine φ.s_bound_ite_apply_res hs fun n τ hp => ?_
  obtain ⟨W, hW, hle⟩ := φ.add_le_s_sup_polynomial_g_nonneg T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - gNonneg wt τ) (fun u hu => ?_) hp
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
    linarith
  · have h1 : ∑ i, φ.sSupGNonnegSSup (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ ((hle u hu).1 i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [(hle u hu).2]

private theorem sum_le_log_polynomial_g_nonneg {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K) := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u / G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨u₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hcard : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := by exact_mod_cast Fintype.card_pos_iff.2 ⟨u₀⟩
  have h1 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w)
    (fun u hu => by linarith [h u hu, hs u u₀ (u.2.trans u₀.2.symm)]) hk
  have h2 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) := by
    rw [← Fintype.sum_fiberwise cl fun u => Real.exp (s u / G)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => by positivity) (mem_univ k))
    rw [sum_congr rfl fun u _ => by rw [hs u u₀ (u.2.trans u₀.2.symm)], sum_const, nsmul_eq_mul, card_univ]
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, mul_add, mul_div_cancel₀ _ h0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_right hG (Real.log_nonneg hcard)]

private theorem s_sup_le_log {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.sSupGNonnegSSup (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.sSupGNonnegSSup (T m) wt / G)) := by
  classical
  refine LogConditionIteApplyRes.s_bound_ite_apply_res (C := φ.G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hle⟩ := φ.add_le_s_sup_polynomial_g_nonneg T wt n τ
  rw [hW] at hp ⊢
  have h1 := φ.sum_le_log_polynomial_g_nonneg W (K := M → Fin (n + 1)) (fun u m => ⟨logLeFinrank (fun a => a) u m, add_strict_bound_matrix ..⟩) hG h0
    (fun u u' h => ?_) (fun u hu => (hle u hu).2) hp
  · have h2 : ∑ u : Fin n → M, Real.exp ((∑ i, φ.sSupGNonnegSSup (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.sSupGNonnegSSup (T m) wt / G)) ^ n := by
      simp only [sum_div, Real.exp_sum, Fintype.sum_pow]
    simp only [h2, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_add,
      Nat.cast_one] at h1
    linarith
  · have hc : logLeFinrank (fun a => a) u = logLeFinrank (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun h m)
    rw [sum_identity_padic_tensor_valuations (fun a => a) u fun m => φ.sSupGNonnegSSup (T m) wt,
      sum_identity_padic_tensor_valuations (fun a => a) u' fun m => φ.sSupGNonnegSSup (T m) wt, hc]

theorem exp_distinct {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.sSupGNonnegSSup (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.sSupGNonnegSSup (T m) wt / G) := by
  classical
  have hmem (m : M) : m ∈ univ.filter (T · ≠ 0) ↔ T m ≠ 0 := by simp
  have hT : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m := by rw [← sum_subtype _ hmem, sum_filter_ne_zero]
  have h1 := φ.s_sup_le_log (fun m : {m // T m ≠ 0} => T m) wt hG h0 (hT ▸ hs)
  obtain ⟨m₀, -, hm₀⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [← hT, ← sum_subtype _ hmem fun m => Real.exp (φ.sSupGNonnegSSup (T m) wt / G), ← div_le_iff₀' h0] at h1
  exact (Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, (hmem m₀).2 hm₀⟩)).1 h1

theorem coeff_distinct (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ) :
    ∃ τ, zMemRange c T n τ ≠ 0 ∧ n * (φ.sSupGNonnegSSup T fun v a => β v (c v a)) ≤ φ.val (zMemRange c T n τ) + gNonneg β τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), zMemRange c T n (fun v l => τ v l) ≠ 0 := log_eq_neg_mul_log c T n ▸ value_ne_zero_node_gt_add h0 n
  obtain ⟨τ₀, -, isSymmPolynomialGNonneg⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image
    (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) => zMemRange c T n (fun v l => τ v l) ≠ 0)
    (fun τ => φ.val (zMemRange c T n fun v l => τ v l) + gNonneg β fun v l => τ v l) ⟨τ₀, by simpa using isSymmPolynomialGNonneg⟩
  refine ⟨_, (mem_filter.1 hτ).2, ?_⟩
  rw [← φ.s_sup_identity_padic_tensor_valuations h0, ← add_eq_card, ← log_eq_neg_mul_log c T n]
  refine φ.s_sup_le_log_polynomial_g_nonneg _ _ (fun σ hσ => le_trans ?_ (hmax σ (by simpa using hσ))) hs
  rw [← φ.s_sup_identity_polynomial_g_nonneg hσ]
  exact φ.s_sup_bound_max_absolute_value hσ fun z hz => by simp [sum_identity_max_absolute_value β (fin_prod_fin_equiv_eq hz)]

end GNonnegMonoGNonnegData
end ArithmeticProofFramework.FlatRealization
