-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.CondExacts

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

structure MatrixMvPolynomialMatrixZeroLocus (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma decide_eq_decide_inj_eq {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (MatrixMvPolynomialMatrixZeroLocus T η) := by
  refine ⟨⟨fun t => decide (T / 2 ≤ t), fun t => ⟨if T / 2 ≤ t then t - T / 2 else t, ?_⟩, fun t t' e e' => ?_⟩⟩
  · split_ifs <;> omega
  · simp only [decide_eq_decide, Fin.mk.injEq] at e e'
    apply Fin.ext
    split_ifs at e' <;> omega

abbrev EncodeBoundElimCharTwoMid (T η : ℕ) := BinaryVector T × BinaryVector η
abbrev EncodeBoundElim (T η : ℕ) := BinaryVector T × F × BinaryVector η
def encodeBoundMaskedFourVertexModel {η : ℕ} (n : F × BinaryVector η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma injective_encode_bound {η : ℕ} : Function.Injective (encodeBoundMaskedFourVertexModel (η := η)) := fun n n' e =>
  Prod.ext (congrFun e none) (funext fun t => congrFun e (some t))
lemma add_eq_a_char_two_mid {T : ℕ} (a b : BinaryVector T) : a + b + b = a := by
  ext t
  simp [add_assoc, CharTwo.add_self_eq_zero]

namespace MatrixMvPolynomialMatrixZeroLocus
variable {T η : ℕ} {submoduleSubmonoidEnd : Type} (G : MatrixMvPolynomialMatrixZeroLocus T η)

def mv_polynomial_polynomial_steps_closed (s : Bool) (d : BinaryVector η) : BinaryVector T := fun t => if G.H t = s then d (G.φ t) else 0
def zMemRange (s : Bool) (g : BinaryVector T) : BinaryVector η := valuationStrictBound (G.H · = s) G.φ g
def elimBind (s : Bool) (m : EncodeBoundElimCharTwoMid T η → BinaryVector η) (i : EncodeBoundElimCharTwoMid T η) : BinaryVector η := m i + G.zMemRange s i.1
def mid (m : EncodeBoundElimCharTwoMid T η → BinaryVector η) (i : EncodeBoundElimCharTwoMid T η) : BinaryVector T := i.1 + G.mv_polynomial_polynomial_steps_closed false (G.elimBind false m i)
def numMemSpan (m : Bool → EncodeBoundElimCharTwoMid T η → BinaryVector η) (s : Bool) (i : EncodeBoundElimCharTwoMid T η) : BinaryVector T := cond s (G.mid (m false) i) i.1
def instIntermediateFieldDist (m : Bool → EncodeBoundElimCharTwoMid T η → BinaryVector η) (s : Bool) (i : EncodeBoundElimCharTwoMid T η) : BinaryVector T := G.numMemSpan m s i + G.mv_polynomial_polynomial_steps_closed s (G.elimBind s (m s) i)
def evalEqUniv (c : EncodeBoundElimCharTwoMid T η → Bool ⊕ submoduleSubmonoidEnd → F) (m : Bool → EncodeBoundElimCharTwoMid T η → BinaryVector η) (s : Bool) (i : EncodeBoundElimCharTwoMid T η) : EncodeBoundElim T η :=
  (G.numMemSpan m s i, inlSubDep c i, G.elimBind s (m s) i)
def valuationBoundCharTwoMid (c : EncodeBoundElimCharTwoMid T η → Bool ⊕ submoduleSubmonoidEnd → F) (m : Bool → EncodeBoundElimCharTwoMid T η → BinaryVector η) (s : Bool) : EncodeBoundElim T η → Option (Bool × Fin η) → F :=
  valuationStrictBound (ClosedAppSubAppData c) (G.evalEqUniv c m s) fun i =>
    elimCondExacts (condExacts (cond s (G.elimBind false (m false) i) i.2) (lead c (G.elimBind true (m true)) i))
def charTwo {V : Type} (s : Bool) (u : EncodeBoundElim T η → V) (g : BinaryVector T) (n : F × BinaryVector η) : V := u (g + G.mv_polynomial_polynomial_steps_closed s n.2, n)

variable {G} {c : EncodeBoundElimCharTwoMid T η → Bool ⊕ submoduleSubmonoidEnd → F} {m : Bool → EncodeBoundElimCharTwoMid T η → BinaryVector η}

lemma inj_unfold_eq {s : Bool} {t : Fin T} (h : G.H t = s) (g : BinaryVector T) : G.zMemRange s g (G.φ t) = g t :=
  dite_eq_left_dite_eq_right_eq (ac := (G.H · = s)) (fun a b ha hb => G.inj a b (ha.trans hb.symm)) h
lemma unfold_exacts_eq_char_two_mid {s : Bool} {g g' : BinaryVector T} (h : ∀ t, G.H t = s → g t = g' t) : G.zMemRange s g = G.zMemRange s g' := by
  funext r
  unfold zMemRange valuationStrictBound
  split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]
lemma mid_identity_char_two_mid (m : EncodeBoundElimCharTwoMid T η → BinaryVector η) (i : EncodeBoundElimCharTwoMid T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, mv_polynomial_polynomial_steps_closed, elimBind, Pi.add_apply]
  split_ifs with h
  · rw [inj_unfold_eq h, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero _
lemma cond_true_add_apply_eq (i : EncodeBoundElimCharTwoMid T η) (t : Fin T) : G.instIntermediateFieldDist m true i t = m (G.H t) i (G.φ t) := by
  simp only [instIntermediateFieldDist, numMemSpan, Bool.cond_true, Pi.add_apply, mid_identity_char_two_mid, mv_polynomial_polynomial_steps_closed, elimBind]
  cases h : G.H t
  · simp
  · simp [inj_unfold_eq h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero]
lemma elim_bind_identity {V : Type} (s : Bool) (u : EncodeBoundElim T η → V) (i : EncodeBoundElimCharTwoMid T η) :
    G.charTwo s u (G.instIntermediateFieldDist m s i) (inlSubDep c i, G.elimBind s (m s) i) = u (G.evalEqUniv c m s i) := by
  rw [charTwo, instIntermediateFieldDist, add_eq_a_char_two_mid, evalEqUniv]
lemma add_iff_elim_bind (s : Bool) (i : EncodeBoundElimCharTwoMid T η) (g : BinaryVector T) (n : F × BinaryVector η) : G.evalEqUniv c m s i = (g + G.mv_polynomial_polynomial_steps_closed s n.2, n) ↔
    G.instIntermediateFieldDist m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n := by
  rw [evalEqUniv, Prod.mk.injEq]
  refine and_congr_left ?_
  rintro rfl
  exact ⟨fun e => by rw [instIntermediateFieldDist, e, add_eq_a_char_two_mid], by rintro rfl; rw [instIntermediateFieldDist, add_eq_a_char_two_mid]⟩

lemma mid_elim_bind {m : EncodeBoundElimCharTwoMid T η → BinaryVector η} (h : NameSpanChartKindData c Prod.fst m) : NameSpanChartKindData c (G.mid m) (G.elimBind false m) := by
  intro i j a b e r d
  rw [mid, mid, d, add_left_inj] at e
  rw [elimBind, elimBind, e, add_left_inj] at d
  exact h i j a b e r d

structure SubringLamCondition (G : MatrixMvPolynomialMatrixZeroLocus T η) (c : EncodeBoundElimCharTwoMid T η → Bool ⊕ submoduleSubmonoidEnd → F) (m : Bool → EncodeBoundElimCharTwoMid T η → BinaryVector η) : Prop where
  fderivIdentityInl : ∀ s i, ClosedAppSubAppData c i → m s (subDep c i) = m s i
  names : ∀ s, NameSpanChartKindData c (G.numMemSpan m s) (m s)

lemma SubringLamCondition.row_injective (h : G.SubringLamCondition c m) (s : Bool) (i j : EncodeBoundElimCharTwoMid T η) (a : ClosedAppSubAppData c i) (b : ClosedAppSubAppData c j)
    (e : G.evalEqUniv c m s i = G.evalEqUniv c m s j) : i = j := by
  simp only [evalEqUniv, Prod.mk.injEq] at e
  refine h.names s i j a b e.1 e.2.1 ?_
  have : G.zMemRange s i.1 = G.zMemRange s j.1 := unfold_exacts_eq_char_two_mid fun t ht => by
    have := congrFun e.1 t
    cases s
    · exact this
    · simpa [numMemSpan, mid_identity_char_two_mid, ht] using this
  simpa only [elimBind, this, add_left_inj] using e.2.2

lemma elim_identity_char_two_mid {V : Type} [Zero V] (h : RangeRenaming c) (ok : G.SubringLamCondition c m) (v : EncodeBoundElimCharTwoMid T η → V) (u : Bool → EncodeBoundElim T η → V) :
    ((∀ s p, G.valuationBoundCharTwoMid c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, InlIdentityInlCondition (fun n => Sum.elim (fun n : F × BinaryVector η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.valuationBoundCharTwoMid c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim encodeBoundMaskedFourVertexModel fun n => encodeBoundMaskedFourVertexModel (0, fun t => G.valuationBoundCharTwoMid c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, InlIdentityInlCondition (fun n => Sum.elim (fun n => G.charTwo false (G.valuationBoundCharTwoMid c m false) g n none)
          (fun n => G.valuationBoundCharTwoMid c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim encodeBoundMaskedFourVertexModel fun n => encodeBoundMaskedFourVertexModel (n.1, fun t => G.valuationBoundCharTwoMid c m true (g, n) (some (false, t))))
        (Sum.elim (G.charTwo false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, InlIdentityInlCondition (fun n : (F × BinaryVector η) ⊕ F × BinaryVector η =>
          Sum.elim (fun _ => 0) (fun n => G.charTwo true (G.valuationBoundCharTwoMid c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim encodeBoundMaskedFourVertexModel fun n => encodeBoundMaskedFourVertexModel (0, fun t => G.charTwo true (G.valuationBoundCharTwoMid c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.charTwo true (u true) g))) ↔
    (∀ s, u s = valuationStrictBound (ClosedAppSubAppData c) (G.evalEqUniv c m s) v) ∧ ∀ i, ClosedAppSubAppData c i → v i = v (subDep c i) := by
  have fl : ∀ s p, G.valuationBoundCharTwoMid c m s p none = 1 ↔ ∃ i, ClosedAppSubAppData c i ∧ G.evalEqUniv c m s i = p :=
    fun s => iff_unfold (r := none) fun _ => rfl
  have fr : ∀ s g n, G.charTwo s (G.valuationBoundCharTwoMid c m s) g n none = 1 ↔
      ∃ i, ClosedAppSubAppData c i ∧ G.instIntermediateFieldDist m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [add_iff_elim_bind])
  have fs : ∀ s g n, G.valuationBoundCharTwoMid c m s (g, n) none = 1 ↔ ∃ i, ClosedAppSubAppData c i ∧ G.numMemSpan m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [evalEqUniv, Prod.mk.injEq])
  have polynomialInProof : ∀ s i, ClosedAppSubAppData c i → G.valuationBoundCharTwoMid c m s (G.evalEqUniv c m s i) = _ := fun s i a => dite_eq_left_dite_eq_right_eq (ok.row_injective s) a
  have nm : ∀ s i j, ClosedAppSubAppData c i → ClosedAppSubAppData c j → G.instIntermediateFieldDist m s i = G.instIntermediateFieldDist m s j →
      (inlSubDep c i, G.elimBind s (m s) i) = (inlSubDep c j, G.elimBind s (m s) j) → i = j := fun s i j a b e e' =>
    ok.row_injective s i j a b (((add_iff_elim_bind s i _ _).2 ⟨e, e'⟩).trans ((add_iff_elim_bind s j _ _).2 ⟨rfl, rfl⟩).symm)
  rw [sub_dep_identity h (G.instIntermediateFieldDist m true) (G.elimBind true (m true)) (fun i => encodeBoundMaskedFourVertexModel (0, G.elimBind true (m true) i)) (fr true),
    card_factorial_identity (ac := ClosedAppSubAppData c) (G.instIntermediateFieldDist m false) (fun i => (inlSubDep c i, G.elimBind false (m false) i))
      (fun i => (inlSubDep c i, G.elimBind true (m true) i)) (fr false) (fs true),
    card_factorial_identity (ac := ClosedAppSubAppData c) Prod.fst (fun i => (0, i.2)) (fun i => (inlSubDep c i, G.elimBind false (m false) i)) ?_ (fs false)]
  · simp only [ne_eq, fl, elim_bind_identity, value_eq_zero_valuation_strict_bound (ok.row_injective _), forall_and]
    constructor
    · rintro ⟨z, e1, e2, e3Impl⟩
      have k : ∀ i, ClosedAppSubAppData c i → u true (G.evalEqUniv c m true i) = v i := fun i a => ((e1 i a).trans (e2 i a)).symm
      refine ⟨⟨?_, z⟩, fun i a => (k i a).symm.trans ((e3Impl i a).trans (k _ (sub_dep_tag_zero h a)))⟩
      rintro (_ | _) i a
      exacts [(e1 i a).symm, k i a]
    · rintro ⟨⟨k, z⟩, e⟩
      exact ⟨z, fun i a => (k false i a).symm, fun i a => (k false i a).trans (k true i a).symm,
        fun i a => (k true i a).trans ((e i a).trans (k true _ (sub_dep_tag_zero h a)).symm)⟩
  · exact fun i a => congrArg (fun w => encodeBoundMaskedFourVertexModel (0, w)) (funext fun t => congrFun (polynomialInProof false i a) (some (false, t)))
  · exact fun i j _ _ e e' => Prod.ext e (Prod.mk.inj (injective_encode_bound e')).2
  · rintro g ⟨ρ, n⟩
    refine ⟨fun a => ?_, by rintro ⟨i, a, rfl, ⟨⟩⟩; simpa using a⟩
    by_cases r : ρ = 0
    · exact ⟨(g, n), by simpa [r] using a, rfl, by rw [r]⟩
    · simp [r] at a
  · exact fun i a => congrArg (fun w => encodeBoundMaskedFourVertexModel (inlSubDep c i, w)) (funext fun t => congrFun (polynomialInProof true i a) (some (false, t)))
  · exact fun i j a b e e' => nm false i j a b e (injective_encode_bound e')
  · exact fun i a => funext fun t => by rw [cond_true_add_apply_eq, cond_true_add_apply_eq, ok.fderivIdentityInl _ i a]
  · intro i a
    rw [elim_bind_identity, polynomialInProof true i a]
    simp only [lead, ite_eq_left a]
    rfl
  · exact fun i j a b e r d => nm true i j a b e (Prod.ext r (Prod.mk.inj (injective_encode_bound d)).2)

end MatrixMvPolynomialMatrixZeroLocus

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
