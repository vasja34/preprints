-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.SInfIntegral

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

private theorem protected_condition (h : ProtectedCondition S T) (h' : ProtectedCondition T U) : ProtectedCondition S U := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def SInfDataProtectedConditionCondition (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : SInfData V, ProtectedCondition w.evalEqSum T

namespace SInfDataProtectedConditionCondition

theorem eval_eq_sum (z : SInfData V) : SInfDataProtectedConditionCondition z.evalEqSum := ⟨z, MaxCondition.refl_impl _, MaxCondition.refl_impl _⟩

theorem congr (h : SInfDataProtectedConditionCondition S) (e : ProtectedCondition S T) : SInfDataProtectedConditionCondition T := let ⟨w, hw⟩ := h; ⟨w, protected_condition hw e⟩

theorem lam_ne_zero (h : SInfDataProtectedConditionCondition T) : T ≠ 0 := let ⟨w, hw⟩ := h; hw.1.finrank_bound.lam_ne_zero w.value_ne_zero_s_inf_integral

theorem valuation_le_mul (h : SInfDataProtectedConditionCondition T) : Integral T := let ⟨w, hw⟩ := h; hw.2.valuation_le_mul w.valuation_le_mul

private theorem sum_eq_submodule {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    SInfDataProtectedConditionCondition (integralInProof (X := fun i _ => Fin (n i + 1)) fun i => equalityTensor (S i)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨_, fun k => S (e k), fun k => n (e k)⟩,
    ProtectedCondition.of_isomorphic (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e) fun x => ?_⟩
  rw [integralInProof, ← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rfl

protected theorem integral_in_proof {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, SInfDataProtectedConditionCondition (T i)) : SInfDataProtectedConditionCondition (integralInProof T) := by
  choose z hz using h
  refine SInfDataProtectedConditionCondition.congr ?_ ⟨MaxCondition.integral_in_proof fun i => (hz i).1, MaxCondition.integral_in_proof fun i => (hz i).2⟩
  refine (sum_eq_submodule (fun p : Σ i, Fin (z i).m => (z p.1).S p.2) fun p => (z p.1).n p.2).congr
    (ProtectedCondition.of_isomorphic (fun _ => Equiv.piCurry fun i j => Fin ((z i).n j + 1)) fun x => ?_)
  rw [integralInProof, Fintype.prod_sigma]
  rfl

protected theorem finrank_eq_submodule (h : SInfDataProtectedConditionCondition T) (n : ℕ) : SInfDataProtectedConditionCondition (tensorPower n T) := SInfDataProtectedConditionCondition.integral_in_proof (X := fun _ : Fin n => Y) fun _ => h

protected theorem kronecker_map_eq_trace (hS : SInfDataProtectedConditionCondition S) (hT : SInfDataProtectedConditionCondition T) : SInfDataProtectedConditionCondition (tensorKroneckerProduct S T) := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨w, hw⟩ := hT
  refine SInfDataProtectedConditionCondition.congr ?_ ⟨hz.1.kronecker_map_eq_trace hw.1, hz.2.kronecker_map_eq_trace hw.2⟩
  exact (SInfDataProtectedConditionCondition.integral_in_proof fun b : Bool => eval_eq_sum (cond b z w)).congr
    ⟨MaxCondition.sub' (fun _ x => (x true, x false)) fun x => Fintype.prod_bool _,
      MaxCondition.sub' (fun _ x b => match b with | true => x.1 | false => x.2) fun x => by
        rw [ArithmeticProofFramework.integralInProof, Fintype.prod_bool]
        rfl⟩

protected theorem exists_eq_succ_of_ne_zero_card_ne_zero {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    SInfDataProtectedConditionCondition (equalityTensor (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine SInfDataProtectedConditionCondition.congr (S := equalityTensor (A := Fin (n + 1)) S) ?_
    ⟨embedding_nonempty_of_card_le S (by simp [hn]), embedding_nonempty_of_card_le S (by simp [hn])⟩
  exact ⟨⟨1, fun _ => S, fun _ => n⟩, single_identity_of_isomorphic _⟩

end SInfDataProtectedConditionCondition
end ArithmeticProofFramework.FlatRealization
