-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.EquivPermRangeChainData
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.TellSetoid

@[expose] public section



open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (vleft)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev ElimCondition (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def evalIdentityPostNode (T : (∀ v, X v) → ℚ) (x : ElimCondition T) : ℚ := T x.1

def setoidInProof (T : (∀ v, X v) → ℚ) (v : V) : Setoid (ElimCondition T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem elim_condition_mul_action_elim_condition (hT : T ≠ 0) : Nonempty (ElimCondition T) :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; ⟨⟨x, hx⟩⟩

theorem eval_identity_ne_zero (hT : T ≠ 0) : evalIdentityPostNode T ≠ 0 :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; Function.ne_iff.2 ⟨⟨x, hx⟩, hx⟩

theorem x_identity_mul_action_elim_condition {x x' : ElimCondition T} (h : ∀ v, setoidInProof T v x x') : x = x' := Subtype.ext (funext h)

private theorem elim_pos_identity {P : Type} [Fintype P] (π : P → V) :
    (elimPos (evalIdentityPostNode T) fun p x => x.1 (π p)) = elimPos T fun p x => x (π p) := by
  classical
  funext z
  rw [elimPos, elimPos, ← sum_filter_of_ne (s := univ) (p := fun x => T x ≠ 0) fun x _ hx h0 => hx (by simp [h0])]
  rw [sum_subtype (p := fun x => T x ≠ 0) (F := inferInstance) _ fun x => by simp]
  rfl

variable (G : Flat)

theorem polynomial_eq_eval_identity [Nonempty V] (y : V → EuclideanPlane) : G.val (labelledTensor T y) = polynomialElimPos G (evalIdentityPostNode T) y (setoidInProof T) := by
  have h : (elimPos T fun v x => x v) = T := funext fun z => by
    rw [elimPos, sum_eq_single z (fun x _ hx => ite_eq_right fun hz => hx (funext hz).symm) (by simp)]
    simp
  conv_lhs => rw [← h, ← elim_pos_identity fun v => v, polynomial_eq_setoid]
  rfl

theorem polynomial_eq_eval_identity_mul_action_elim_condition [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (y : V × A → EuclideanPlane) :
    G.val (labelledTensor (subalgebraEquivPermRangeChainData T A) y) = polynomialElimPos G (evalIdentityPostNode T) y fun p => setoidInProof T p.1 := by
  have h : subalgebraEquivPermRangeChainData T A = elimPos T fun p x => x p.1 := funext fun z => sum_congr rfl fun x _ => hq_eq Iff.rfl
  rw [h, ← elim_pos_identity Prod.fst, polynomial_eq_setoid]
  rfl

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem log_eq_submodule_card (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : logEquivPermRangeChainData T v = submodule_card_power_estimates (setoidInProof T v) := by
  classical
  rw [logEquivPermRangeChainData, submodule_card_power_estimates, setoidInProof, Nat.card_congr (Setoid.quotientKerEquivRange _), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)

@[reducible] def mulActionElimCondition (h : EquivPermRangeChainData T ξ Y Γ ρ) : MulAction Γ (ElimCondition T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem setoid_bound_convex_hull_perimeters (h : EquivPermRangeChainData T ξ Y Γ ρ) (e : E) : setoidInProof T (.inl false) ≤ setoidInProof T (.inr e) :=
  fun x x' hx => h.zXConditionY x.1 x'.1 x.2 x'.2 hx e

theorem setoid_bound_mul_action_elim_condition (h : EquivPermRangeChainData T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') : setoidInProof T (.inr e) ≤ setoidInProof T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem let_i_in_proof_equiv_perm_range_chain_data (h : EquivPermRangeChainData T ξ Y Γ ρ) (g : Γ) (x : ElimCondition T) :
    letI := mulActionElimCondition h; evalIdentityPostNode T (g • x) = evalIdentityPostNode T x := h.inv g x.1

theorem let_i_in_proof_mul_action_elim_condition (h : EquivPermRangeChainData T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := mulActionElimCondition h; TellCondition Γ (setoidInProof T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem let_i_in_proof_convex_hull_perimeters (h : EquivPermRangeChainData T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := mulActionElimCondition h; TellConditionTellSetoid Γ (setoidInProof T v) := by
  let := mulActionElimCondition h
  have end' : ∀ s, TellConditionTellSetoid Γ (setoidInProof T (.inl s)) := fun s x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [end' s, (end' false).mono (setoid_bound_convex_hull_perimeters h e)]

end chain

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
