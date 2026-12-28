-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.FailPerm

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

variable {H G Bl matrixCenterInvariant L Y X : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixCenterInvariant] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def LogIdentityCondition (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (evalEqZeroCondNonemptyOfCardLe fl v p.1, p.2)) : ℤ)

lemma mv_polynomial_equiv_fin_of_card_eq_gt {Λ : Type} {M : ℕ} {i2_impl : DecidableEq H} {i3_impl : Fintype (H × G)}
    {i4_impl : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @SignTypeCondition H (H × G) _ i2_impl i3_impl i4_impl (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (hasDerivAtInProof : (L → F) → Λ) : LogIdentityCondition Y fl (fun y v => hasDerivAtInProof fun l => y (v, l)) t := by
  obtain ⟨A, h1, h2⟩ := h
  let mvPolynomialToXSignType : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v x w => A v (hasDerivAtInProof x) fun p => mvPolynomialToXSignType fun k => w ((decide (p.1 ≠ v), p.2), k), fun y => ?_⟩
  rw [h2]
  refine (sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => mvPolynomialToXSignType)) (by simp) fun u _ => ?_).symm
  refine prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ ?_)
  rintro ⟨a, i⟩ ⟨b, hb⟩
  refine congrArg mvPolynomialToXSignType (funext fun k => congrArg u (Prod.ext (Prod.ext ?_ rfl) rfl))
  by_cases ha : a = v
  · simp [evalEqZeroCondNonemptyOfCardLe, ha]
  · cases b
    · exact absurd hb ha
    · have : fl i a = v := hb
      subst this
      simp [evalEqZeroCondNonemptyOfCardLe, ha]

lemma mono_identity_sign_type (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : SubmoduleAddMonoidAlgebraFrame) * mono j (1, a) := by
  rcases s with _ | _ | _ <;> simp [mono]
lemma mono_eq_submodule_to_x_sign_type (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : SubmoduleAddMonoidAlgebraFrame) := by
  rw [mono_identity_sign_type]; simp [mono, ← AddMonoidAlgebra.one_def]
def mulEqSubmonoid (p : Prop) : SignType := if p then 1 else 0
lemma mono_identity_to_x_sign_type (j : ℕ) (p : Prop) : mono j (mulEqSubmonoid p, 0) = adjoinEqTop p := by
  by_cases h : p <;> simp [mono_eq_submodule_to_x_sign_type, mulEqSubmonoid, h]
lemma extend_in_proof {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]
  split_ifs
  exacts [hg _, he _]

variable (B : FamElimInrDepNilData X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : BsImpl J z ↪ (matrixCenterInvariant → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def signTypeToXSignType (u : (DualNumber ⊕ matrixCenterInvariant) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (encardLeB nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (mulEqSubmonoid (I (toX fun p => u (.inr p))), 0) fun d => B.signType lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def signTypeEqualityGadgets (v : H) (u : (DualNumber ⊕ matrixCenterInvariant) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (encardLeB nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (mulEqSubmonoid (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma sign_type_le_d_to_x_sign_type {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(signTypeToXSignType lo hi B I toX nm u).2| ≤ D := by
  rw [signTypeToXSignType]
  split_ifs
  · refine extend_in_proof (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2
      fin_cases c <;> simp [FamElimInrDepNilData.signType, abs_le] <;> omega
  · simp
lemma sign_type_le_d {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(signTypeEqualityGadgets B nm v₀ A v u).2| ≤ D := by
  refine extend_in_proof (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
  rintro (j | o)
  · simp only [Sum.elim_inl]
    split_ifs <;> simp [h]
  · simp

def valToXSignType (j : ℕ) : MatrixSubmoduleGoodFailData H G matrixCenterInvariant L Y where
  TotalDegreeValuationSubringConditionMvPolynomialIdentity u := mono j (signTypeToXSignType lo hi B I toX nm u)
  artinLSeriesFilter v u := mono j (signTypeEqualityGadgets B nm v₀ A v u)
  good c y h := by simp [signTypeToXSignType, h, mono_eq_submodule_to_x_sign_type]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (evalEqZeroCondNonemptyOfCardLe fl v p.1, p.2)) : ℤ))

include hA in
lemma to_x_eq_term (j : ℕ) (st : BsImpl J z) (y : H × L → F) :
    ∑ u, (valToXSignType lo hi B I toX nm v₀ A j).detEqFromCols fl (encardLeB nm st) y u = B.term lo hi j I (toX y) st := by
  simp only [MatrixSubmoduleGoodFailData.detEqFromCols, valToXSignType, signTypeToXSignType, signTypeEqualityGadgets, Sum.elim_inl, Sum.elim_inr, (encard_bound nm).extend_apply, inl_iff_cond_fail, ← mul_sum]
  rcases st with a | o
  · have : ¬ MaximalIdealMembership (J := J) (z := z) (.inl a) (.inr true) := fun h => h a rfl
    simp only [this, ite_false, mono_eq_submodule_to_x_sign_type, Sum.elim_inl, FamElimInrDepNilData.term, hA]
    push_cast
    rw [SignType.coe_one, one_mul, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_congr rfl fun v _ => mono_identity_sign_type _ _ _, prod_mul_distrib,
      prod_eq_single (f := fun v => mono j (1, _)) v₀ (fun v _ hvImpl => by simp [hvImpl, mono_eq_submodule_to_x_sign_type]) (by simp)]
    simp
  · have : MaximalIdealMembership (J := J) (z := z) (.inr o) (.inr true) := nofun
    simp only [this, ite_true, Sum.elim_inr, mono_identity_to_x_sign_type, prod_identity]
    have key : ∀ u : (H × G) × Y → F, (∀ v (p : (Bool × G) × Y), u (evalEqZeroCondNonemptyOfCardLe fl v p.1, p.2) = 0) ↔ u = 0 := fun u =>
      ⟨fun h => funext fun q => h q.1.1 ((false, q.1.2), q.2), fun h _ _ => by simp [h]⟩
    simp only [key]
    rw [sum_identity_unit (p := True) (by simp) (by simp), one_identity_convex_hull_perimeters, mul_one]
    rcases o with _ | d
    exacts [mono_identity_to_x_sign_type _ _, rfl]

lemma to_x_eq_zero (j : ℕ) {c : DualNumber ⊕ matrixCenterInvariant → F} (hc : ¬ ∃ st, encardLeB nm st = c) (y : H × L → F) :
    ∑ u, (valToXSignType lo hi B I toX nm v₀ A j).detEqFromCols fl c y u = 0 := by
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v₀) ?_)
  simp only [valToXSignType, signTypeEqualityGadgets, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc]
  simp [mono]

include hA in
lemma to_x_identity (j : ℕ) (s : ThreeSymbols) (x : Bl → H × L → F) :
    (valToXSignType lo hi B I toX nm v₀ A j).inlGt fl κ s x = B.matrixNeNatAbs lo hi j κ I (fun b => toX (x b)) s := by
  rw [MatrixSubmoduleGoodFailData.inlGt, matrix_in_proof_cond_fail nm s (fun b c => ∑ u, (valToXSignType lo hi B I toX nm v₀ A j).detEqFromCols fl c (x b) u)
    fun b c hc => to_x_eq_zero lo hi B I toX nm v₀ A fl j hc _]
  simp only [to_x_eq_term lo hi B I toX nm v₀ A fl hA, FamElimInrDepNilData.matrixNeNatAbs]

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
