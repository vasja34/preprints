-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.OfIsomorphic

@[expose] public section

open Finset

namespace ArithmeticProofFramework.PointImpl

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def ackMembership (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : ackMembership V ≠ 0 := fun h => by simpa [ackMembership] using congrFun h fun _ => ()

theorem univ_prod_gt [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    IsRationalTensorRestriction S (equalityTensor (A := A) (univ : Finset V)) := by
  have hS : S = ∑ a, fun z : ∀ v, X v => ∏ v, α a v (z v) := funext fun z => by simp [h]
  rw [hS]
  refine (IsRationalTensorRestriction.mpr_in_proof fun a => IsRationalTensorRestriction.prod_gt_of_isomorphic (α a) (one_ne_zero' (V := V))).trans ?_
  exact IsRationalTensorRestriction.sub' (fun _ x => x.1) fun x => by simp [tensorKroneckerProduct, ackMembership]

theorem push_in_proof_one_ne_zero [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    IsRationalTensorRestriction (push h (equalityTensor (A := Bool) (univ : Finset V))) (equalityTensor (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty V' := ⟨h v₀⟩
  refine univ_prod_gt (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b : Bool, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v hvImpl => hvImpl ▸ H v⟩
  simp only [Fintype.prod_boole, key, push, equalityTensor, mem_univ, forall_const]
  rw [Fintype.sum_eq_single (z (h v₀) v₀)]
  · exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl
  · exact fun b hb => ite_eq_right fun H => hb (H v₀).symm

theorem prod_gt_one_ne_zero (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    IsRationalTensorRestriction (fun z : ∀ v, Fin n → X v => (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (tensorKroneckerProduct (tensorPower k S) (tensorPower (n - k) T)) := by
  have hc : sᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hs]
  refine IsRationalTensorRestriction.sub' (fun _ x => (fun j => x ((s.equivFinOfCardEq hs).symm j),
    fun j => x ((sᶜ.equivFinOfCardEq hc).symm j))) fun z => ?_
  simp only [tensorKroneckerProduct, tensorPower]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ, ← (s.equivFinOfCardEq hs).symm.prod_comp,
    ← (sᶜ.equivFinOfCardEq hc).symm.prod_comp]

theorem add_eq_range_one_ne_zero [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, tensorPower n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      IsRationalTensorRestriction (W k) (tensorKroneckerProduct (equalityTensor (A := powersetCard k (univ : Finset (Fin n))) univ) (tensorKroneckerProduct (tensorPower k S) (tensorPower (n - k) T))) := by
  refine ⟨fun k => ∑ s : powersetCard k (univ : Finset (Fin n)),
    fun z => (∏ i ∈ s.1, S fun v => z v i) * ∏ i ∈ s.1ᶜ, T fun v => z v i, funext fun z => ?_,
    fun k => IsRationalTensorRestriction.mpr_in_proof fun s => prod_gt_one_ne_zero S T s.1 (mem_powersetCard.1 s.2).2⟩
  simp only [tensorPower, Pi.add_apply, Finset.sum_apply]
  rw [prod_add, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_coe_sort]
  simp only [compl_eq_univ_sdiff]

omit [Fintype V] in
theorem if_congr_mem_insert_eq {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    equalityTensor {u, v} z = if z u = z v then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, true_and, and_true]
  exact ⟨fun H => H.1, fun H => ⟨H, H.symm⟩⟩

omit [Fintype V] in
theorem log_identity_eq_integral {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    logIdentity en A = integralInProof (X := fun e _ => A e) fun e => equalityTensor (A := A e) {en e false, en e true} := by
  funext z
  simp only [logIdentity, integralInProof, if_congr_mem_insert_eq, Fintype.prod_boole]

theorem a_nonpos_one_ne_zero {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact absurd (h n) (not_le.2 ((div_lt_iff₀ (not_le.1 ha)).1 hn))

end ArithmeticProofFramework.PointImpl
