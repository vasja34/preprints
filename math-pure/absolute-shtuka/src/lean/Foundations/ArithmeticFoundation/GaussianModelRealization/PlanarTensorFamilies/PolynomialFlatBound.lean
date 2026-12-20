-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.SSupIdentity
public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Telescope
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.PolynomialBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (vleft)
open IsPretransitiveSegmentTheory
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem key_disjoint_eq {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v} (h : ∀ v ∈ S, x v = x' v) :
    T x = T x' := by
  have key : ∀ D : Finset V, Disjoint D S → T (D.piecewise x' x) = T x := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D hvImpl ih =>
      intro hD
      rw [disjoint_insert_left] at hD
      rw [piecewise_insert, hS v hD.1, ih hD.2]
  rw [← key Sᶜ disjoint_compl_left]
  congr 1
  funext v
  by_cases hvImpl : v ∈ S
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using hvImpl), h v hvImpl]
  · rw [piecewise_eq_of_mem _ _ _ (by simpa using hvImpl)]

theorem polynomial_bound_polynomial_flat_bound (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S) (c : ∀ v, X v → I)
    (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane) (q : V) :
    F.val (labelledTensor T y) + ((vleft fun v : (insert q S : Finset V) => y v) - vleft fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (labelledTensor (rationalInProof {u} q c T) y) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self ..⟩⟩
  let h : V → S := fun v => if hvImpl : v ∈ S then ⟨v, hvImpl⟩ else ⟨u, hu⟩
  have hh : ∀ v (hvImpl : v ∈ S), h v = ⟨v, hvImpl⟩ := fun v hvImpl => dite_eq_left hvImpl
  let c' : (∀ v, X v) → I := fun x => c u (x u)
  have hG : MatrixAlgCondition G (push h T) ⟨u, hu⟩ c' :=
    fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g fun v => z (h v) v, fun x => hc g (x u)⟩
  have core := polynomial_bound_planar_tensor_families F (push_ne_zero h0 h) hG (fun v => y v) (y q)
  have before : F.val (labelledTensor T y) ≤ F.val (labelledTensor (push h T) fun v : S => y v) := by
    refine F.value_nonneg_ne_iff_le (X := fun _ : S => ∀ v, X v) Subtype.val T (push h T) (fun _ _ => 1)
      (fun s a => Function.update x₀ s a) (fun z => ?_) y
    rw [prod_const_one, one_mul]
    refine key_disjoint_eq hS fun v hvImpl => ?_
    rw [hh v hvImpl]
    exact (Function.update_self ..).symm
  have after : F.val (labelledTensor (sMul (push h T) ⟨u, hu⟩ c') (elimResidualByPow (y q) fun v : S => y v)) ≤
      F.val (labelledTensor (rationalInProof {u} q c T) y) := by
    have hy : (elimResidualByPow (y q) fun v : S => y v) = y ∘ fun o : Option S => o.elim q Subtype.val := by
      ext (_ | v) <;> rfl
    rw [hy, ← F.push']
    refine F.finrank_bound (IsRationalTensorRestriction.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun z => ?_) y
    simp only [push, sMul, rationalInProof, mem_singleton, forall_eq, Option.elim, hh u hu, c']
    exact if_congr Iff.rfl (key_disjoint_eq hS fun v hvImpl => by rw [hh v hvImpl]) rfl
  have hg : F.g (elimResidualByPow (y q) fun v : S => y v) = F.g fun v : (insert q S : Finset V) => y v :=
    F.le_antisymm_log_eq (by ext b; simp [Option.exists])
  rw [← F.vleft_identity, ← F.vleft_identity, ← hg]
  linarith

end ArithmeticProofFramework.FlatRealization
