-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.SchemeAt

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory

variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : NodePosSigmaData B}

theorem exists_inl_inr (t : SignTypeValCondition D Z' W') {S : FamImpl B Z' W' V X'} {T : FamImpl B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : SignTypeValCondition D Z W, (∀ b, t'.sumSmallGt b = t.sumSmallGt b) ∧ (∀ i, t'.evalNeTop i = t.evalNeTop i) ∧
      IsRationalTensorRestriction (t.recInProof S) (t'.recInProof T) := by
  let t' : SignTypeValCondition D Z W :=
    { FrameCondition := t.FrameCondition, TrdegOverCondition := t.TrdegOverCondition, Dc := t.Dc, η := t.η
      u := fun b l z => k (t.u b l (e.symm z))
      θ := fun b l z => t.θ b l (e.symm z) }
  let r : ∀ p, SetoidMembership X' t.SetoidMembershipSignElimination p → SetoidMembership X t'.SetoidMembershipSignElimination p := fun p => match p with
    | .inl v => g v
    | .inr _ => id
  refine ⟨t', fun _ => rfl, fun _ => rfl, IsRationalTensorRestriction.sub' r fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg _ ?_) rfl
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => ?_
  simp only [h, t', r, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
  rfl

variable {FrameCondition TrdegOverCondition : Type} {Dc : D.J → Type} [Fintype FrameCondition] [Nonempty FrameCondition] [Fintype TrdegOverCondition] [Nonempty TrdegOverCondition]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def inlMemCone (l : B → Fin n → FrameCondition) (x : ∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p) : ∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i => (l (D.nodeDist j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem inl_eq_node (T : FamImpl B Z W V X) (z : B → Fin n → Z × FrameCondition) (w : B → Fin n → W)
    (x : ∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p) : (schemeAt D FrameCondition TrdegOverCondition Dc T).finrankEqSubmodule n z w x =
      if x = inlMemCone (fun b i => (z b i).2) x ∧
          ∀ a, D.optionInProof a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.finrankEqSubmodule n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  simp only [FamImpl.finrankEqSubmodule, schemeAt, Fintype.prod_ite_zero]
  refine ite_congr (propext ⟨fun h => ⟨funext ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩)
    (fun _ => rfl) fun _ => rfl
  rintro (p | j)
  · rfl
  · exact funext fun i => (h i).2 j

open Classical in
def updateInr (u : B → (Fin n → Z × FrameCondition) → Fin n → W) (θ : B → (Fin n → Z × FrameCondition) → ℚ)
    (φ : D.J → (∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p) → ℚ) (x₀ : ∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p) :
    SignTypeValCondition D (Fin n → Z) (Fin n → W) where
  FrameCondition := Fin n → FrameCondition
  TrdegOverCondition := Fin n → TrdegOverCondition
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def inlUpdateInr (u : B → (Fin n → Z × FrameCondition) → Fin n → W) (θ : B → (Fin n → Z × FrameCondition) → ℚ)
    (φ : D.J → (∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p) → ℚ) (x₀ : ∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p) :
    ∀ p, (Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X (.inl p)) → SetoidMembership (fun v => Fin n → X v) (updateInr u θ φ x₀).SetoidMembershipSignElimination p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def toFunInvFunConvexHullPerimeters : (B → Fin n → FrameCondition) × (B → Fin n → Z) ≃ (B → Fin n → Z × FrameCondition) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_identity_to_fun_inv_fun {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℚ) :
    (if c then ∑ z, f z else 0) = ∑ z, if c then f z else 0 := by
  split_ifs <;> simp

theorem scheme_at_eq_update_inr {P₀ : Type} (T : FamImpl B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × FrameCondition) → Fin n → W) (θ : B → (Fin n → Z × FrameCondition) → ℚ)
    {φ : D.J → (∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p) → ℚ} (hφ : InrCondition (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p) :
    isLeftComapSubmodule (Sum.map pl id) φ (((schemeAt D FrameCondition TrdegOverCondition Dc T).finrankEqSubmodule n).fderivEqMul u θ) x =
      (updateInr u θ φ x₀).recInProof (T.finrankEqSubmodule n) fun p => inlUpdateInr u θ φ x₀ p (x (.inl p)) := by
  classical
  have elimPos : ∀ (l : B → Fin n → FrameCondition) (x' : ∀ p, Fin n → SetoidMembershipSchemeAt D FrameCondition TrdegOverCondition Dc X p),
      (∀ p, (Sum.map pl id p).isLeft → x' p = x p) → x' = inlMemCone l x' → x' = inlMemCone l x := fun l x' h1 h2 => by
    have h3 : ∀ p, x' (.inl p) = x (.inl p) := fun p => h1 _ rfl
    rw [h2]
    funext p
    rcases p with p | j
    · exact h3 p
    · simp only [inlMemCone, h3]
  have hnew : ∀ (l : B → Fin n → FrameCondition) p, (Sum.map pl id p).isLeft → inlMemCone l x p = x p := fun l p hp => by
    rcases p with p | j
    · rfl
    · simp at hp
  have hφ' : ∀ (l : B → Fin n → FrameCondition) j, φ j (inlMemCone l x) = (updateInr u θ φ x₀).η j (l (D.nodeDist j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) := fun l j => hφ j _ _ fun p hp => by
    rcases p with p | j'
    · simp at hp
    · obtain rfl : j' = j := by simpa using hp
      rw [Function.update_self]
      rfl
  simp only [isLeftComapSubmodule, FamImpl.fderivEqMul, mul_sum, SignTypeValCondition.recInProof]
  simp only [sum_identity_to_fun_inv_fun]
  rw [sum_comm, ← (toFunInvFunConvexHullPerimeters (B := B) (Z := Z) (FrameCondition := FrameCondition) (n := n)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (inlMemCone l x) _ (by simp), ite_eq_left (hnew l), inl_eq_node, mul_ite, mul_ite, mul_zero, mul_zero]
  · refine @if_ctx_congr _ _ _ _ (_) _ _ _ _ ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ (fun _ => ?_) fun _ => rfl
    · funext p
      rcases p with p | j <;> rfl
    · rw [prod_congr rfl fun j _ => hφ' l j]
      rfl
  · intro x' _ hx
    split_ifs with h1
    · rw [inl_eq_node, ite_eq_right fun h => hx (elimPos l x' h1 h.1), mul_zero, mul_zero]
    · rfl

end ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory
