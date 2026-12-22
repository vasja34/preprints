-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat
public import ArithmeticFoundation.TensorValuations.LabelledTensors.ComapSubmodule
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.PosProdPUnit
import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.NodeBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace FamImpl

theorem mul_eq_fin_prod_fin_equiv [Fintype B] [DecidableEq B] [Fintype Z] (T : FamImpl B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.finrankEqSubmodule (m * ν)).fderivEqMul u' θ' x =
        ∏ s, (T.finrankEqSubmodule ν).fderivEqMul (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  TensorFamilyValuation.mul_eq_fin_prod_fin_equiv T m ν u θ hθ

end FamImpl

def reduceOrder (node : A → B) (pos : A → EuclideanPlane) (b : B) : Set EuclideanPlane := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace FamNodeData
variable (ψ : FamNodeData P B G)

theorem value_nonneg_labelled_tensor (T : FamImpl B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  TensorFamilyValuation.value_nonneg_labelled_tensor ψ T y
theorem pow (T : FamImpl B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.finrankEqSubmodule n) y = n * ψ.val T y :=
  TensorFamilyValuation.pow ψ T y n
theorem fam_bound (T : FamImpl B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (FamImpl.famLabelledTensors B (T.fderivEqMul u θ)) y ≤ ψ.val T y :=
  TensorFamilyValuation.fam_bound ψ T y u θ
theorem log_identity_matrix (hG : 0 < G) : ∃ F : TensorValuation P, ψ.StrictDerivationCondition F id id :=
  TensorFamilyValuation.log_identity_matrix ψ hG

theorem node_identity (hG : 0 < G) {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (ArithmeticActionDenCondition : B → Finset M) (hM : ∀ b, (ArithmeticActionDenCondition b).Nonempty) :
    ψ.val (T.famSetoidMembership node ArithmeticActionDenCondition) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (ArithmeticActionDenCondition b).card :=
  TensorFamilyValuation.node_identity ψ h0 y node pos ArithmeticActionDenCondition hM
theorem pos_bound_decidable_eq {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  TensorFamilyValuation.pos_bound_decidable_eq ψ b pos f
theorem pos_bound_tensor_valuation {F : TensorValuation P} (hF : ψ.StrictDerivationCondition F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  TensorFamilyValuation.pos_bound_tensor_valuation ψ hF b pos
theorem elim_le_pos (hG : 0 < G) {F : TensorValuation P} (hF : ψ.StrictDerivationCondition F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  TensorFamilyValuation.elim_le_pos ψ hG hF b pos q

theorem pos_bound_reduce_order (hG : 0 < G) {F : TensorValuation P} (hF : ψ.StrictDerivationCondition F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  TensorFamilyValuation.pos_bound_reduce_order ψ hF b pos pos'

theorem exists_lim_sig {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → FamNodeData P B G) : ∃ ψ : FamNodeData P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : FamImpl B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  TensorFamilyValuation.exists_lim_sig hG 𝒰 Ψ
end FamNodeData

section ext
variable {Q P₀ : Type} (F : TensorValuation Q) (ι : P₀ → Q) (hG0Impl : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include hG0Impl hG

theorem node_bound [Nonempty V] {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, NodePolynomialCondition F (T.finrankEqSubmodule n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : FamNodeData P₀ B G, ψ.StrictDerivationCondition F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  TensorFamilyValuation.node_bound (F := F.comapSubmodule ι) hG0Impl hG h0 y node pos s r fun n M _ ArithmeticActionDenCondition u θ hNeInProof =>
    (congrArg (fun y => F.val (labelledTensor _ y)) (Sum.comp_elim ..)).trans_le (h n M ArithmeticActionDenCondition u θ hNeInProof)

theorem inl_le_s {J : Type} [Fintype J] (p₀ : P₀) {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → InrCondition y φ → isLeftComapSubmodule y φ ((T.finrankEqSubmodule n).fderivEqMul u θ) ≠ 0 →
      F.val (labelledTensor (isLeftComapSubmodule y φ ((T.finrankEqSubmodule n).fderivEqMul u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤ n * s) :
    ∃ ψ : FamNodeData (P₀ ⊕ J) B G, ψ.StrictDerivationCondition F ι Sum.inl ∧ ψ.val T y ≤ s :=
  TensorFamilyValuation.inl_le_s (F := F.comapSubmodule ι) hG0Impl hG p₀ h0 y s h
end ext

end ArithmeticProofFramework.FlatRealization
