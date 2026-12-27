-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.IntegralIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (vleft)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlane)
  {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem quotient_identity_convex_hull_perimeters {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out (s := s) x))

open Classical in
private theorem quotient_identity_tell_setoid {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    rationalInProof S q (fun _ a => Quotient.mk σ a.out) (elimPos w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x) then w x else 0 := by
  simp only [rationalInProof, elimPos]
  rw [← sum_const_zero (s := (univ : Finset Ω)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const_zero, ← ite_and]
  obtain ⟨o, ho⟩ := hS
  refine hq_eq ⟨fun hz p => ⟨hz.2 p, ?_⟩, fun hz => ⟨fun u hu => ?_, fun p => (hz p).1⟩⟩
  · rw [(hz u).1, (hz q).2 rfl, quotient_identity_convex_hull_perimeters (h u hu)]
  · rintro rfl
    rw [← hz.1 o ho, hz.2 o, quotient_identity_convex_hull_perimeters (h o ho)]

omit [Fintype P] in
theorem integral_identity_identity_tell_setoid {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = integralIdentity y S := by
  have := hS.coe_sort
  rw [G.vleft_identity, vleft_eq_integral_identity]

private theorem integral_identity_bound_convex_hull_perimeters {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    polynomialElimPos G w y (setoid_tell_setoid κ {q} σ) ≤ polynomialElimPos G w y κ + (integralIdentity y (insert q S) - integralIdentity y S) * submodule_card_power_estimates σ := by
  classical
  have tell := G.polynomial_bound (elimPos w fun p => Quotient.mk (κ p)) y S hS (fun _ a => Quotient.mk σ a.out)
    (fun z hz u hu v hvImpl => by
      obtain ⟨x, hx⟩ := exists_exists_ne_zero_of_sum_ne_zero_ite_eq hz
      rw [hx u, hx v, quotient_identity_convex_hull_perimeters (h u hu), quotient_identity_convex_hull_perimeters (h v hvImpl)]) q
  rw [integral_identity_identity_tell_setoid G y hS, integral_identity_identity_tell_setoid G y (insert_nonempty q S), ← Nat.card_eq_fintype_card] at tell
  refine le_trans (G.finrank_bound (IsRationalTensorRestriction.sub' (fun p (a : Quotient (setoid_tell_setoid κ {q} σ p)) =>
    (Quotient.mk (κ p) a.out, Quotient.mk σ a.out)) fun z => Eq.symm ?_) y) tell
  refine (quotient_identity_tell_setoid w hS h q _).trans (sum_congr rfl fun x _ => hq_eq (forall_congr' fun p => ?_))
  have hz : z p = Quotient.mk _ x ↔ setoid_tell_setoid κ {q} σ p (z p).out x := Quotient.eq_mk_iff_out
  dsimp only
  rw [hz, Quotient.eq, Quotient.eq]
  generalize (z p).out = x'
  by_cases hp : p = q
  · rw [setoid_identity_hv_impl κ σ (mem_singleton.2 hp)]
    exact and_congr_right fun _ => imp_iff_right hp
  · rw [setoid_identity_trans κ σ (notMem_singleton.2 hp)]
    simp [hp]

theorem integral_identity_bound_tell_setoid {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    polynomialElimPos G w y (setoid_tell_setoid κ N σ) ≤ polynomialElimPos G w y κ + (integralIdentity y (N ∪ S) - integralIdentity y S) * submodule_card_power_estimates σ := by
  induction N using Finset.induction_on with
  | empty => simp [setoid_identity_integral_identity]
  | insert q N _ ih =>
    have step := integral_identity_bound_convex_hull_perimeters G w y (κ := setoid_tell_setoid κ N σ) (σ := σ) (hS.mono (subset_union_right (s₁ := N)))
      (fun u hu => (mem_union.1 hu).elim (fun hN => by simp [setoid_tell_setoid, hN]) fun hu => (setoid_bound_integral_identity ..).trans (h u hu)) q
    rw [setoid_identity_planar_tensor_families, insert_union]
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def TellCondition (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def TellConditionTellSetoid (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem setoid_in_proof_tell_setoid : TellCondition Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] in
theorem TellCondition.degree_of_le_n {s s' : Setoid Ω} (h : TellCondition Γ s) (h' : TellCondition Γ s') : TellCondition Γ (s ⊓ s') :=
  fun g x x' hx => ⟨h g x x' hx.1, h' g x x' hx.2⟩

omit [Fintype Ω] [Fintype P] in
theorem TellCondition.setoid_tell_setoid (h : ∀ p, TellCondition Γ (κ p)) (hσ : TellCondition Γ σ) (N : Finset P) (p : P) : TellCondition Γ (setoid_tell_setoid κ N σ p) := by
  unfold SetoidSubsetConvexHullTheory.setoid_tell_setoid
  split_ifs
  exacts [(h p).degree_of_le_n hσ, h p]

omit [Fintype Ω] in
theorem TellConditionTellSetoid.mono {s s' : Setoid Ω} (h : TellConditionTellSetoid Γ s) (hs : s ≤ s') : TellConditionTellSetoid Γ s' :=
  fun x x' => (h x x').imp fun _ hg => hs hg

@[reducible] def TellCondition.mulActionQuotient {s : Setoid Ω} (h : TellCondition Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def TellCondition.cardLeFactorial {s : Setoid Ω} (h : TellCondition Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.mulActionQuotient
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem TellCondition.quotient_identity {s : Setoid Ω} (h : TellCondition Γ s) (g : Γ) (x : Ω) :
    h.cardLeFactorial g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem integral_identity_le_setoid_tell_setoid (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, TellCondition Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : TellCondition Γ σ) (hσ' : TellConditionTellSetoid Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (q : P) :
    polynomialElimPos G w y κ + (integralIdentity y (insert q S) - integralIdentity y S) * submodule_card_power_estimates σ ≤ polynomialElimPos G w y (setoid_tell_setoid κ {q} σ) := by
  classical
  let := hσ.mulActionQuotient
  have : MulAction.IsPretransitive Γ (Quotient σ) := ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
    (hσ' x x').imp fun _ hg => Quotient.sound hg⟩
  have key := polynomial_bound_polynomial_flat_bound G (I := Quotient σ) (fun p => (hκ p).cardLeFactorial) (elimPos w fun p => Quotient.mk (κ p))
    (elim_pos_ne_zero h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g z => ?_) S (fun p hp z a => ?_)
    hu (fun _ a => Quotient.mk σ a.out) (fun g a => ?_) y q
  · rw [vleft_eq_integral_identity, vleft_eq_integral_identity, ← Nat.card_eq_fintype_card] at key
    refine key.trans (G.finrank_bound (elim_pos_integral_identity w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
      z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' hx hz => ?_) fun z => ?_) y)
    · have hx' := Quotient.exact hx
      refine ⟨hz.1.trans (Quotient.sound (setoid_bound_integral_identity κ {q} σ p hx')), fun hp => (hz.2 hp).trans (Quotient.sound ?_)⟩
      have hle : setoid_tell_setoid κ {q} σ p ≤ σ := by simp [setoid_tell_setoid, hp]
      exact hle hx'
    · rw [quotient_identity_tell_setoid w (singleton_nonempty u) (by simpa using h)]
      exact sum_congr rfl fun x _ => hq_eq Iff.rfl
  · rw [elimPos, elimPos, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulAction.toPerm_apply, hw]
    exact hq_eq (forall_congr' fun p => by rw [← (hκ p).quotient_identity, Equiv.apply_eq_iff_eq])
  · congr 1
    refine Function.update_eq_self_iff.2 (Quotient.inductionOn₂ a (z p) fun x x' => Quotient.sound ?_)
    rw [hS p hp]
    trivial
  · induction a using Quotient.inductionOn
    rw [(hκ u).quotient_identity, quotient_identity_convex_hull_perimeters h, quotient_identity_convex_hull_perimeters h]
    rfl

theorem integral_identity_le_setoid (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, TellCondition Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : TellCondition Γ σ) (hσ' : TellConditionTellSetoid Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (N : Finset P) :
    polynomialElimPos G w y κ + (integralIdentity y (N ∪ S) - integralIdentity y S) * submodule_card_power_estimates σ ≤ polynomialElimPos G w y (setoid_tell_setoid κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [setoid_identity_integral_identity]
  | insert q N _ ih =>
    have step := integral_identity_le_setoid_tell_setoid G y (κ := setoid_tell_setoid κ N σ) hw h0 (TellCondition.setoid_tell_setoid hκ hσ N)
      (fun x x' hx => hsep x x' fun p => setoid_bound_integral_identity κ N σ p (hx p)) hσ hσ' (S := N ∪ S)
      (fun p hp => by rw [mem_union, not_or] at hp; simp [setoid_tell_setoid, hp.1, hS p hp.2])
      (mem_union_right _ hu) ((setoid_bound_integral_identity ..).trans h) q
    rw [setoid_identity_planar_tensor_families, insert_union]
    linarith

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
