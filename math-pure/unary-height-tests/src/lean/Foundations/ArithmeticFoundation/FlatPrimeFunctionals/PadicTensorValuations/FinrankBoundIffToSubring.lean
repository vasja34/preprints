-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.PolynomialGNonneg
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]



theorem hq_eq {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

theorem ite_ne_right_iff_finrank_bound_iff_to_subring {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p := (ite_ne_right_iff.1 h).1

def finrankBoundIffToSubring (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then equalityTensor S fun v => (z v).2 else if ∀ v, (z v).2 = m₀ then 1 else 0

private def rangeIffComap {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) := {i | b (a i)}

private theorem unfold_eq_in_proof_finrank_bound_iff_to_subring {A : Type} [Fintype A] {n : ℕ} (b : A → Bool) (a : Fin n → A) :
    #(rangeIffComap b a) = logLeFinrank b a true := by
  unfold rangeIffComap logLeFinrank
  congr

private theorem enc_identity (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M) (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  refine ⟨fun P μ k => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm k) else m₀,
    fun P ν i => if h : #P = n₁ ∧ i ∈ P then ν (P.equivFinOfCardEq h.1 ⟨i, h.2⟩) else m₀,
    fun P hP => ⟨fun μ μ' => ?_, fun ν ν' => ⟨fun h => funext fun k => ?_, ?_⟩, fun ν i hi => by simp [hi]⟩⟩
  · simp only [hP, dite_true, funext_iff]
    exact ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩), fun h k => h _ (Subtype.prop _)⟩
  · simpa [hP] using h _ ((P.equivFinOfCardEq hP).symm k).2
  · rintro rfl _ _
    rfl

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem prod_mul_distrib_prod_eq_one_not_mem (z : ∀ v, Fin n → X v × M) :
    tensorPower n (finrankBoundIffToSubring b o S m₀ T) z = tensorPower n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ rangeIffComap (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ rangeIffComap (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [tensorPower, finrankBoundIffToSubring, prod_mul_distrib]
  congr 1
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1 = true
    · rw [ite_eq_left hi, equalityTensor, ite_eq_left fun u hu v hvImpl => h.1 u hu v hvImpl i (by simp [rangeIffComap, hi])]
    · rw [ite_eq_right hi, ite_eq_left fun v => h.2 v i (by simp [rangeIffComap, hi])]
  · by_contra hNeInProof
    have h1 := fun i => prod_ne_zero_iff.1 hNeInProof i (mem_univ i)
    refine h ⟨fun u hu v hvImpl i hi => ?_, fun v i hi => ?_⟩
    · have h2 := h1 i
      rw [ite_eq_left (by simpa [rangeIffComap] using hi), equalityTensor] at h2
      exact ite_ne_right_iff_finrank_bound_iff_to_subring h2 u hu v hvImpl
    · have h2 := h1 i
      rw [ite_eq_right (by simpa [rangeIffComap] using hi)] at h2
      exact ite_ne_right_iff_finrank_bound_iff_to_subring h2 v

private theorem filter_congr_prod_ne_zero_iff_eq (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : tensorPower n T x ≠ 0) (v : V) : rangeIffComap (b v) (x v) = rangeIffComap (b o) (x o) :=
  filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem sum_identity_finrank_bound_iff_to_subring (wt : ∀ v, X v → ℝ) (c : ℝ) (x : ∀ v, Fin n → X v) :
    ∑ v, ∑ i, (wt v (x v i) + if v = o ∧ b v (x v i) then c else 0) =
      ∑ v, ∑ i, wt v (x v i) + #(rangeIffComap (b o) (x o)) * c := by
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ hvImpl => by simp [hvImpl]) (by simp)]
  simp [rangeIffComap, ← sum_filter]

theorem value_ne_zero_finrank_bound_iff_to_subring (h0 : T ≠ 0) : finrankBoundIffToSubring b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [finrankBoundIffToSubring, equalityTensor] using hx⟩

private theorem log_identity_finrank_bound_iff_to_subring (n₁ : ℕ) :
    Real.log (Fintype.card (Fin n₁ → M)) = n₁ * Real.log (Fintype.card M) := by simp

private theorem add_eq_log_finrank_bound_iff_to_subring (φ : GNonnegMonoGNonnegData V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.sSupGNonnegSSup (finrankBoundIffToSubring b o S m₀ T) (fun v a => wt v a.1) ≤
      φ.sSupGNonnegSSup T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.s_bound_ite_apply_res (value_ne_zero_finrank_bound_iff_to_subring h0) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := fin_prod_fin_equiv_eq hz
  set τ : ∀ v, X v → ℕ := fun v => logLeFinrank Prod.fst (z v)
  set n₁ := #(rangeIffComap (b o) fun i => (z o i).1) with hn₁
  obtain ⟨enc, _, hcode⟩ := enc_identity m₀ n n₁
  have nonnegativeLeMax (x : ∀ v, Fin n → X v × M) (hx : ∀ v, logLeFinrank (fun a => a) (x v) = σ v) :
      zMemRange (fun _ a => a) T n τ (fun v i => (x v i).1) = tensorPower n T fun v i => (x v i).1 :=
    ite_eq_left_eq _ _ fun v => key_sum_identity_eq Prod.fst ((hx v).trans (hσ v).symm)
  have hτ : zMemRange (fun _ a => a) T n τ (fun v i => (z v i).1) ≠ 0 := by
    have h1 := value_ne_zero_matrix hz
    rw [prod_mul_distrib_prod_eq_one_not_mem] at h1
    exact nonnegativeLeMax z hσ ▸ left_ne_zero_of_mul h1
  have hτ' : zMemRange (fun _ a => a) T n τ ≠ 0 := Function.ne_iff.2 ⟨_, hτ⟩
  have hres : MaxCondition (zMemRange (fun _ a => a) (finrankBoundIffToSubring b o S m₀ T) n σ)
      (tensorKroneckerProduct (zMemRange (fun _ a => a) T n τ) (equalityTensor (A := Fin n₁ → M) S)) := by
    refine not_forall_prod_eq_zero (fun v a => (fun i => (a i).1, enc (rangeIffComap (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => logLeFinrank (fun a => a) a = σ v ∧ ∀ i ∉ rangeIffComap (b v) fun i => (a i).1, (a i).2 = m₀)
      (fun x hx => ?_) fun x hx => ?_
    · rw [ite_eq_left_eq _ _ fun v => (hx v).1, prod_mul_distrib_prod_eq_one_not_mem, tensorKroneckerProduct, nonnegativeLeMax x fun v => (hx v).1]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hNeInProof => ?_)
      have hm := filter_congr_prod_ne_zero_iff_eq hb hNeInProof
      have hcard : #(rangeIffComap (b o) fun i => (x o i).1) = n₁ := by
        rw [hn₁, unfold_eq_in_proof_finrank_bound_iff_to_subring, unfold_eq_in_proof_finrank_bound_iff_to_subring]
        exact congrFun (key_sum_identity_eq (fun a : X o × M => b o a.1) ((hx o).1.trans (hσ o).symm)) true
      simp only [equalityTensor, hm, (hcode _ hcard).1]
      exact hq_eq (and_iff_left fun v => hm v ▸ (hx v).2)
    · by_contra hNeInProof
      have h1 := value_ne_zero_matrix hNeInProof
      rw [prod_mul_distrib_prod_eq_one_not_mem] at h1
      exact hx fun v => ⟨fin_prod_fin_equiv_eq hNeInProof v, filter_congr_prod_ne_zero_iff_eq hb (left_ne_zero_of_mul h1) v ▸
        (ite_ne_right_iff.1 (right_ne_zero_of_mul h1)).1.2 v⟩
  have h1 := φ.mono hres hp
  have h2 := φ.add_le_s_sup (fun _ a => a)
    (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) T n τ hτ'
  rw [φ.unit S hτ', log_identity_finrank_bound_iff_to_subring] at h1
  rw [sum_identity_max_absolute_value _ (fin_prod_fin_equiv_eq hτ), sum_identity_finrank_bound_iff_to_subring] at h2
  rw [sum_identity_max_absolute_value _ hσ]
  linarith

private theorem log_bound_finrank_bound_iff_to_subring (φ : GNonnegMonoGNonnegData V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    (φ.sSupGNonnegSSup T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) ≤
      φ.sSupGNonnegSSup (finrankBoundIffToSubring b o S m₀ T) fun v a => wt v a.1 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.s_bound_ite_apply_res h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hτ := fin_prod_fin_equiv_eq hz
  set n₁ := #(rangeIffComap (b o) (z o)) with hn₁
  obtain ⟨_, dec, hcode⟩ := enc_identity m₀ n n₁
  have h1 := φ.unit (M := Fin n₁ → M) S hp
  have h2 := φ.add_le_mul_ite_apply_res (T := finrankBoundIffToSubring b o S m₀ T) (wt := fun v a => wt v a.1) (w := gNonneg wt τ)
    (R := tensorKroneckerProduct (zMemRange (fun _ a => a) T n τ) (equalityTensor (A := Fin n₁ → M) S))
    (fun v a i => (a.1 i, dec (rangeIffComap (b v) a.1) a.2 i)) (fun v a => logLeFinrank (fun a => a) a.1 = τ v)
    (fun x hx => ?_) (fun x hx => by rw [tensorKroneckerProduct, value_eq_zero_matrix _ T hx, zero_mul])
    (fun x hx => (sum_identity_max_absolute_value wt hx).le) (value_ne_zero_of_isomorphic hp (ne_iff_arbitrary S))
  · rw [log_identity_finrank_bound_iff_to_subring] at h1
    rw [sum_identity_max_absolute_value _ hτ, sum_identity_finrank_bound_iff_to_subring, ← sum_identity_max_absolute_value wt hτ]
    linarith
  · rw [tensorKroneckerProduct, ite_eq_left_eq _ T hx, prod_mul_distrib_prod_eq_one_not_mem]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hNeInProof => ?_)
    have hm := filter_congr_prod_ne_zero_iff_eq hb hNeInProof
    have hcard : #(rangeIffComap (b o) (x o).1) = n₁ := by
      refine Eq.trans ?_ hn₁.symm
      rw [unfold_eq_in_proof_finrank_bound_iff_to_subring, unfold_eq_in_proof_finrank_bound_iff_to_subring, key_sum_identity_eq (b o) ((hx o).trans (hτ o).symm)]
    simp only [equalityTensor, hm, (hcode _ hcard).2.1]
    exact hq_eq (and_iff_left fun v => (hcode _ hcard).2.2 _).symm

theorem log_identity_padic_tensor_valuations (φ : GNonnegMonoGNonnegData V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.sSupGNonnegSSup (finrankBoundIffToSubring b o S m₀ T) (fun v a => wt v a.1) =
      φ.sSupGNonnegSSup T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 :=
  le_antisymm (add_eq_log_finrank_bound_iff_to_subring φ h0 hb wt) (log_bound_finrank_bound_iff_to_subring φ h0 hb wt)

end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
