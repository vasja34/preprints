module

public import SmithLayers.Rectangle

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

variable {D B E : Type} [Fintype D] [Fintype B] [Fintype E]
  [DecidableEq B] [DecidableEq D]

def insertActive (q : D → ℤ) : (Active q → ℤ) →ₗ[ℤ] (D → ℤ) where
  toFun y d := if h : q d ≠ 0 then y ⟨d,h⟩ else 0
  map_add' x y := by funext d; by_cases h : q d = 0 <;> simp [h]
  map_smul' c x := by funext d; by_cases h : q d = 0 <;> simp [h]

def selectActive (q : D → ℤ) : (D → ℤ) →ₗ[ℤ] (Active q → ℤ) :=
  LinearMap.funLeft ℤ ℤ Subtype.val

omit [Fintype D] [DecidableEq D] in
theorem insert_selected (q : D → ℤ) (x : Active q → ℤ) :
    selectActive q (insertActive q x) = x := by
  funext d
  simp [selectActive,insertActive,LinearMap.funLeft_apply,d.property]

theorem active_scaled (q : D → ℤ) (x : D → ℤ) :
    insertActive q (scaled q x) = (Matrix.diagonal q).mulVec x := by
  funext d
  rw [Matrix.mulVec_diagonal]
  by_cases h : q d = 0 <;> simp [insertActive, scaled, h]

theorem pair_matrices (v : (D → ℤ) ≃ₗ[ℤ] (B → ℤ)) :
    let V := LinearMap.toMatrix' v.toLinearMap
    let W := LinearMap.toMatrix' v.symm.toLinearMap
    V * W = 1 ∧ W * V = 1 := by
  constructor
  · apply Matrix.mulVec_injective
    funext x
    simp [← Matrix.mulVec_mulVec]
  · apply Matrix.mulVec_injective
    funext x
    simp [← Matrix.mulVec_mulVec]

variable {M : Matrix E B ℤ} {q : D → ℤ}

/-- From an ordinary rectangular diagonal form, discard only zero rows.
Insert the zero positions on the input side when recording the tests. -/
theorem Rectangular.reform (a : Rectangular M q) : Reform M (Matrix.diagonal q) := by
  classical
  obtain ⟨v,s,u,e⟩ := a
  let X := (insertActive q).comp ((LinearMap.fst ℤ _ _).comp u.toLinearMap)
  let Y := u.symm.toLinearMap.comp ((LinearMap.inl ℤ _ _).comp (selectActive q))
  refine ⟨LinearMap.toMatrix' v.toLinearMap, LinearMap.toMatrix' v.symm.toLinearMap,
    LinearMap.toMatrix' X, LinearMap.toMatrix' Y, (pair_matrices v).1, (pair_matrices v).2,
    Matrix.mulVec_injective ?_,Matrix.mulVec_injective ?_⟩
  · funext x
    simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, X,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,e,LinearMap.fst_apply, active_scaled]
  · funext x
    simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Y,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,← active_scaled,insert_selected,LinearMap.inl_apply]
    exact u.symm_apply_eq.mpr (e x).symm

theorem diagonal_iff : Reform M (Matrix.diagonal q) ↔ Rectangular M q :=
  ⟨Reform.rectangular, Rectangular.reform⟩

theorem Smith.presents (a : Smith M q) : ∃ e : B ≃ D, Presents M (q ∘ e) :=
  a.1.reform.entries

theorem Smith.rank (a : Smith M q) (K : Type) [Field K] [DecidableEq K] :
    (intMatrixCast K M).rank = (Finset.univ.filter fun i => (q i : K) ≠ 0).card :=
  field_rank a.1.reform K

theorem Smith.rational (a : Smith M q) : (intMatrixCast ℚ M).rank = Fintype.card (Active q) :=
  (rational_count a.1.reform).trans (Fintype.card_subtype _).symm

end SmithLayers.Integral
