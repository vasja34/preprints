-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ArgVal
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)


noncomputable section

lemma exists_equiv_perm (α : Type) [Fintype α] : ∃ c : Equiv.Perm α, ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, h, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

lemma exists_equiv_perm_deduction {Y Z : Type} [Fintype Y] (v : Y → Z) : ∃ σ : Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β : Type) (w : Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z => exists_equiv_perm {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c (v p) ⟨p, rfl⟩).2,
    fun β w h p q e => hc (v p) _ (fun q => w q) (fun ⟨q, e⟩ => ?_) ⟨p, rfl⟩ ⟨q, e⟩⟩
  generalize v p = z at e
  subst e
  exact h q

abbrev ArgDeduction (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace ArgDeduction
variable {C A Pl U : Type} {T T' l : ℕ} (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (arg : C → A → BinaryVector T × (Pl ⊕ U))

def inrGtDeduction : ArgDeduction C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
def existsMvPolynomialAeval : ArgDeduction C A Pl U → BinaryVector T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
def aevalIdentityDeduction (ρ : Equiv.Perm A) : Equiv.Perm (ArgDeduction C A Pl U) := ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
def mulEqDiagonal : ArgDeduction C A Pl U × BinaryVector T' → Option A → Option (Option (Pl × BinaryVector T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none

lemma exists_inr_inl_deduction (o : Pl × BinaryVector T') :
    ∃! p : (ArgDeduction C A Pl U × BinaryVector T') × Option A, mulEqDiagonal p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨c | _ | p | p, g⟩, _ | i⟩ <;> simp [mulEqDiagonal]
  rintro rfl
  simp

variable (x : Pl × BinaryVector T' → SubmoduleIdealMvPowerSeries l)
def derivMemW (u : BinaryVector T → U → F) : Option (Pl ⊕ U) → BinaryVector T' → SubmoduleIdealMvPowerSeries l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
def adjoinEqMvPolynomial (u : BinaryVector T → U → F) (p : ArgDeduction C A Pl U) (g : BinaryVector T') : SubmoduleIdealMvPowerSeries l := derivMemW ε x u (inrGtDeduction arg p) (g + existsMvPolynomialAeval ε arg p)
def argInl (u : BinaryVector T → U → F) : ArgDeduction C A Pl U × BinaryVector T' → Option A → SubmoduleIdealMvPowerSeries l
  | (p, g), none => adjoinEqMvPolynomial ε arg x u p g
  | (.inl c, g), some r => adjoinEqMvPolynomial ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0

structure DeductionImpl (σ : Equiv.Perm (ArgDeduction C A Pl U)) (ρ : Equiv.Perm A) (a : ArgDeduction C A Pl U × BinaryVector T' → Option A → SubmoduleIdealMvPowerSeries l) :
    Prop where
  sat : ∀ v i, IsSaturatedImpl x (mulEqDiagonal v i) (a v i)
  own : ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (existsMvPolynomialAeval ε arg p - existsMvPolynomialAeval ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (aevalIdentityDeduction ρ p, g) (some r)

variable {σ : Equiv.Perm (ArgDeduction C A Pl U)} {ρ : Equiv.Perm A}
lemma arg_inl_arg : (argInl ε arg x).Injective := fun u u' e => by
  ext G j
  simpa [argInl, adjoinEqMvPolynomial, derivMemW, inrGtDeduction, existsMvPolynomialAeval] using congrFun₃ e (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2

lemma deduction_arg (s1 : ∀ p, inrGtDeduction arg (σ p) = inrGtDeduction arg p) (u : BinaryVector T → U → F) : DeductionImpl ε arg x σ ρ (argInl ε arg x u) where
  sat := by rintro ⟨c | _ | p | p, g⟩ (_ | i) <;> simp [mulEqDiagonal, IsSaturatedImpl, argInl, adjoinEqMvPolynomial, derivMemW, inrGtDeduction, existsMvPolynomialAeval]
  own c t g := rfl
  var p g := by simp only [argInl, adjoinEqMvPolynomial, s1, add_assoc, sub_add_cancel]
  fac := by rintro (c | c) g r <;> rfl

variable {ε arg x} in
lemma DeductionImpl.a_eq_arg_inl {a} (h : DeductionImpl ε arg x σ ρ a)
    (s2 : ∀ (β : Type) (w : ArgDeduction C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, inrGtDeduction arg q = inrGtDeduction arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = argInl ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  generalize hu : (fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2) = u
  have k : ∀ p g, a (p, g) none = ArgDeduction.adjoinEqMvPolynomial ε arg x u p g := fun p g => by
    have e1 := s2 _ (fun q => a (q, g + existsMvPolynomialAeval ε arg p - existsMvPolynomialAeval ε arg q) none)
      (fun q => by rw [h.var]; congr 2; abel) p (.inr (inrGtDeduction arg p)) rfl
    simp only [add_sub_cancel_right, show existsMvPolynomialAeval ε arg (.inr (inrGtDeduction arg p)) = 0 from rfl, sub_zero] at e1
    have e2 := h.sat (.inr (inrGtDeduction arg p), g + existsMvPolynomialAeval ε arg p) none
    rw [e1, ArgDeduction.adjoinEqMvPolynomial]
    generalize inrGtDeduction arg p = v at e2 ⊢
    rcases v with _ | o | j
    exacts [e2, e2, by ext q; simp [derivMemW, ← hu]]
  ext1 ⟨p, g⟩
  ext1 i
  rcases i with _ | r
  · exact k p g
  rcases p with ⟨c, t⟩ | v
  · exact (r2 _ (fun t => a (.inl (c, t), g) (some r)) (fun t => h.fac _ g r) t r).trans ((h.own c r g).trans (k _ g))
  · have := h.sat (.inr v, g) (some r)
    rcases v with _ | o | j <;> exact this

variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
lemma arg_inl_eq_deduction (s1 : ∀ p, inrGtDeduction arg (σ p) = inrGtDeduction arg p)
    (s2 : ∀ (β : Type) (w : ArgDeduction C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, inrGtDeduction arg q = inrGtDeduction arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ : (ArgDeduction C A Pl U × BinaryVector T' → Option A → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) :
    ∑ u, Φ (argInl ε arg x u) = ∑ a, adjoinEqTop (DeductionImpl ε arg x σ ρ a) * Φ a :=
  Fintype.sum_of_injective _ (arg_inl_arg ε arg x) _ _
    (fun a ha => by rw [value_eq_zero_convex_hull_perimeters fun h => ha ⟨_, (h.a_eq_arg_inl s2 r2).symm⟩, zero_mul])
    fun u => by rw [one_identity_equivalence_loc (deduction_arg ε arg x s1 u), one_mul]

lemma arg_inl_eq_elim (φ : C → (A → F) → SubmoduleAddMonoidAlgebraFrame) (t₀ : A) (u : BinaryVector T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => argInl ε arg x u (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2)) =
      ∏ G, ∏ c, φ c fun r => Sum.elim (fun o => x (o, (ε.symm (G + (arg c r).1)).1) (ε.symm (G + (arg c r).1)).2)
        (u (G + (arg c r).1)) (arg c r).2 := by
  rw [← ε.toEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_comm.trans ?_
  refine prod_congr rfl fun q _ => prod_congr rfl fun c _ => congrArg _ (funext fun r => ?_)
  have : ε (g + (ε.symm (arg c r).1).1, q + (ε.symm (arg c r).1).2) = ε (g, q) + (arg c r).1 := by
    rw [← Prod.mk_add_mk, map_add, ε.apply_symm_apply]
  rcases e : (arg c r).2 with o | o <;> simp [argInl, adjoinEqMvPolynomial, derivMemW, inrGtDeduction, existsMvPolynomialAeval, e, this]

end ArgDeduction
end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
