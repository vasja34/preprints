-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section

lemma true_and_eq_iff_gt_algebra_map_identity {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) {j : J} {p : P} (h : ν j = p) :
    existsMatrixFull (fun _ => 1) ν v p = v j := by
  subst h
  simp only [existsMatrixFull, true_and, hν.eq_iff]
  exact sum_identity_bool j v
lemma value_eq_zero_sum_product_formulas {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    existsMatrixFull (fun _ => 1) ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [value_eq_zero_convex_hull_perimeters fun e => h ⟨j, e.2⟩, zero_mul]

namespace MatrixSubmoduleSrcData
variable (𝓛 : MatrixSubmoduleSrcData)
abbrev SubfieldExplicitInequalities := 𝓛.MatrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixValFrameCellsData
abbrev SubmoduleValuationSubringAlgebraMapIdentity := (Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleMatchingTransfer × Option 𝓛.SubmoduleSubmonoidEnd) ⊕ 𝓛.SubfieldExplicitInequalities × Option (Fin 𝓛.b)
abbrev ValuationSubringToLexSrc := Option (Fin 𝓛.b) ⊕ 𝓛.SubmoduleSubmonoidEnd
abbrev MatrixSubmoduleValuationSubring := (𝓛.MatrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.ValuationSubringToLexSrc

def valuationSubringAlgebraMapIdentity (rw : 𝓛.SubmoduleValuationSubringAlgebraMapIdentity → F) (ad : BinaryVector 𝓛.T) (u : 𝓛.SubfieldExplicitInequalities) : 𝓛.ValuationSubringToLexSrc → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.encodeBoundMaskedFourVertexModel (ad, u))
def valuationSubringTwoNegCondition (c : Fin (𝓛.H + 1)) (rw : 𝓛.SubmoduleValuationSubringAlgebraMapIdentity → F) (s : 𝓛.TwoNegCondition × 𝓛.submoduleMatchingTransfer) : 𝓛.ValuationSubringToLexSrc → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (valuationLeOne 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def valuationSubringSumProductFormulas (c : Fin (𝓛.H + 1)) (rw : 𝓛.SubmoduleValuationSubringAlgebraMapIdentity → F) (ad : BinaryVector 𝓛.T) (ar : 𝓛.MatrixSubmoduleValuationSubring → F) : 𝓛.ValuationSubringValuationCondition → 𝓛.ValuationSubringToLexSrc → F :=
  Sum.elim (𝓛.valuationSubringTwoNegCondition c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.valuationSubringAlgebraMapIdentity rw ad (.inr u)))
def ClosedAppSubAppData (c : Fin (𝓛.H + 1)) (d : 𝓛.ValuationSubringToLexSrc → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = valuationLeOne 𝓛.b c
def NullCondition (c : Fin (𝓛.H + 1)) (d : 𝓛.ValuationSubringToLexSrc → F) (n : Option 𝓛.MatrixCenterInvariant) : Prop :=
  (𝓛.ClosedAppSubAppData c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.encodeBoundMaskedFourVertexModel m k
def elimInlAlgebraMapIdentity (c : Fin (𝓛.H + 1)) (rw : 𝓛.SubmoduleValuationSubringAlgebraMapIdentity → F) (d : 𝓛.ValuationSubringValuationCondition → 𝓛.ValuationSubringToLexSrc → F) (y : 𝓛.Cc → F) : 𝓛.Cc → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (adjoinEqTop (𝓛.ClosedAppSubAppData c (d k.1))) (adjoinEqTop k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end MatrixSubmoduleSrcData

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} (p : ShapeKindData 𝓛)

def algebraMapIdentitySumProductFormulas (g : BinaryVector 𝓛.T) (k : 𝓛.MatrixSubmoduleValuationSubring) : F :=
  existsMatrixFull (fun _ => 1) (𝓛.ψ p.centerInvariant) (fun o => 𝓛.valuationSubringAlgebraMapIdentity (p.submoduleMatrixSubmodule o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma elim_inl_iff_valuation_bound {c : Fin (𝓛.H + 1)} {g : BinaryVector 𝓛.T} {d : 𝓛.ValuationSubringValuationCondition → 𝓛.ValuationSubringToLexSrc → F}
    (h : ∀ i, 𝓛.NullCondition c (d i) (p.submoduleGetLeftBind c g i)) (y : 𝓛.Cc → F) :
    (∀ k, y k = 𝓛.elimInlAlgebraMapIdentity c (p.submoduleMatrixSubmodule g) d y k) ↔ ∀ k, y k = p.valuationBoundCharTwoMid c g k := by
  have act : ∀ i, (adjoinEqTop (𝓛.ClosedAppSubAppData c (d i)) : F) = p.valuationBoundCharTwoMid c g (.inr (i, .inl true)) := fun i =>
    propext_exacts_eq (by simp [(h i).1])
  have key : (∀ i, y (.inr (i, .inl true)) = p.valuationBoundCharTwoMid c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.elimInlAlgebraMapIdentity c (p.submoduleMatrixSubmodule g) d y k = p.valuationBoundCharTwoMid c g k := by
    rintro e (k | ⟨i, (_ | _) | t⟩)
    · rfl
    · simp [MatrixSubmoduleSrcData.elimInlAlgebraMapIdentity, e, valuationBoundCharTwoMid, mul_identity_tactic_sign_type, and_comm]
    · exact act i
    · simp only [MatrixSubmoduleSrcData.elimInlAlgebraMapIdentity, e, valuationBoundCharTwoMid, Sum.elim_inr, Sum.elim_inl]
      rcases hi : p.submoduleGetLeftBind c g i with _ | m
      · simp
      · simp [(h i).2 m hi]
  exact ⟨fun H k => (H k).trans (key (fun i => (H _).trans (act i)) k),
    fun H k => (H k).trans (key (fun i => H _) k).symm⟩

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma c_identity_algebra_map_identity (c : Fin (𝓛.H + 1)) : normedFieldEqNorm (valuationLeOne 𝓛.b c) = c := k_identity (c.2.trans_le hb)

lemma valuation_subring_iff_algebra_map_identity (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) (u : 𝓛.SubfieldExplicitInequalities) :
    𝓛.ClosedAppSubAppData c (𝓛.valuationSubringAlgebraMapIdentity (p.submoduleMatrixSubmodule g) g u) ↔ p.matrixSubmoduleSubmodule (g, u) = some c := by
  simp only [MatrixSubmoduleSrcData.ClosedAppSubAppData, MatrixSubmoduleSrcData.valuationSubringAlgebraMapIdentity, submoduleMatrixSubmodule, Sum.elim_inl, Sum.elim_inr]
  rcases p.matrixSubmoduleSubmodule (g, u) with _ | c'
  · simp
  · simp only [Option.elim_some, Option.elim_none, true_and, Option.some.injEq]
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    rw [← c_identity_algebra_map_identity hb c, ← c_identity_algebra_map_identity hb c']; exact congrArg normedFieldEqNorm e

variable {p} (ok : p.SubringLamCondition)
include ok

omit hb in
lemma inr_eq_center_invariant (g : BinaryVector 𝓛.T) (q : 𝓛.MatrixSubmodule) (t : Fin 𝓛.b) : p.submoduleMatrixSubmodule g (.inr (.inl q, some t)) = p.centerInvariant (g, q) t := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 g q)
  simp [submoduleMatrixSubmodule, centerInvariant, e]

lemma center_invariant_eq_inl (o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule) (c : Fin (𝓛.H + 1)) : normedFieldEqNorm (p.centerInvariant o) = c ↔ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c := by
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  simp [centerInvariant, e, c_identity_algebra_map_identity hb, Fin.ext_iff]
lemma matrix_submodule_le_pow (c : Fin (𝓛.H + 1)) : #{o | normedFieldEqNorm (p.centerInvariant o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [center_invariant_eq_inl hb ok] using ok.2.2.2.2 c
lemma center_invariant_lt_add (o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule) : normedFieldEqNorm (p.centerInvariant o) < 𝓛.H + 1 := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  rw [(center_invariant_eq_inl hb ok o c).2 e]; exact c.2

variable (hψ : 𝓛.InjectiveInlCondition)
include hψ

lemma null_condition_gt_inl (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) (a : 𝓛.MatrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) {S : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.centerInvariant o = (g, a) ∧ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c) :
    𝓛.NullCondition c (fun k => p.algebraMapIdentitySumProductFormulas g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (hψ p.centerInvariant (matrix_submodule_le_pow hb ok) (center_invariant_lt_add hb ok)).1
  have hitImpl : ∀ o, 𝓛.ψ p.centerInvariant o = (g, a) → (fun k => p.algebraMapIdentitySumProductFormulas g (a, k)) = 𝓛.valuationSubringAlgebraMapIdentity (p.submoduleMatrixSubmodule o.1) o.1 (.inl o.2) :=
    fun o e => funext fun k => true_and_eq_iff_gt_algebra_map_identity inj _ e
  split_ifs with h
  · obtain ⟨e, e'⟩ := (hS _).1 h.choose_spec
    rw [hitImpl _ e]
    refine ⟨by simpa using (p.valuation_subring_iff_algebra_map_identity hb ..).2 e', ?_⟩
    rintro _ ⟨⟩ k; rfl
  · refine ⟨⟨fun a' => ?_, fun e => absurd rfl e⟩, nofun⟩
    by_cases h' : ∃ o, 𝓛.ψ p.centerInvariant o = (g, a)
    · obtain ⟨o, e⟩ := h'
      rw [hitImpl o e] at a'
      exact absurd ⟨o, (hS o).2 ⟨e, (p.valuation_subring_iff_algebra_map_identity hb ..).1 a'⟩⟩ h
    · exact absurd ((value_eq_zero_sum_product_formulas _ h').symm.trans a'.1) zero_ne_one

lemma null_condition_valuation_subring (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) (i : 𝓛.ValuationSubringValuationCondition) :
    𝓛.NullCondition c (𝓛.valuationSubringSumProductFormulas c (p.submoduleMatrixSubmodule g) g (p.algebraMapIdentitySumProductFormulas g) i) (p.submoduleGetLeftBind c g i) := by
  rcases i with s | q | r | u
  · simp only [MatrixSubmoduleSrcData.NullCondition, MatrixSubmoduleSrcData.ClosedAppSubAppData, MatrixSubmoduleSrcData.valuationSubringSumProductFormulas, MatrixSubmoduleSrcData.valuationSubringTwoNegCondition, submoduleMatrixSubmodule, submoduleGetLeftBind, Sum.elim_inl, Sum.elim_inr]
    rcases p.src (g, c, s.1) s.2 with _ | n <;> simp
  · simp only [MatrixSubmoduleSrcData.valuationSubringSumProductFormulas, submoduleGetLeftBind, Sum.elim_inr, Sum.elim_inl]
    exact null_condition_gt_inl hb ok hψ c g (.inl (c, q)) fun o => ⟨fun e => ⟨e, (center_invariant_eq_inl hb ok o c).1
      ((hψ p.centerInvariant (matrix_submodule_le_pow hb ok) (center_invariant_lt_add hb ok)).2 o g _ e)⟩, And.left⟩
  · simp only [MatrixSubmoduleSrcData.valuationSubringSumProductFormulas, submoduleGetLeftBind, Sum.elim_inr, Sum.elim_inl]
    exact null_condition_gt_inl hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [MatrixSubmoduleSrcData.NullCondition, MatrixSubmoduleSrcData.valuationSubringSumProductFormulas, submoduleGetLeftBind, Sum.elim_inr, p.valuation_subring_iff_algebra_map_identity hb]
    split_ifs with e
    · refine ⟨by simp [e], ?_⟩
      rintro _ ⟨⟩ k; rfl
    · simp [e]
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound
