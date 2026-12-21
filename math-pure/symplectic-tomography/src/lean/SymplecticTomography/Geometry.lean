module
public import Mathlib

@[expose] public section

/-! Positive symplectic forms and their block coordinates. Mathlib's J is
the negative of the form matrix used in the text. Its stabilizer is identical. -/

noncomputable section
open Matrix Set
open scoped Matrix.Norms.Operator

namespace SymplecticTomography

abbrev Sq (ι : Type) := Matrix ι ι ℝ
abbrev Vec (ι : Type) := ι → ℝ
abbrev Phase (ι : Type) := ι ⊕ ι
abbrev Form (ι : Type) := Sq (Phase ι)
abbrev Label (ι : Type) := Vec (Phase ι)

section Pair
variable {ι : Type} [Fintype ι] {A : Sq ι}

def pair (A : Sq ι) (x y : Vec ι) : ℝ := x ⬝ᵥ A *ᵥ y
def energy (v : Vec ι) (A : Sq ι) := pair A v v

omit [Fintype ι] in
theorem symmetric (h : A.PosDef) : Aᵀ = A := isHermitian_iff_isSymm.mp h.1

omit [Fintype ι] in
theorem entry_symm (h : A.PosDef) (i j : ι) : A j i = A i j :=
  congrArg (fun M : Sq ι => M i j) (symmetric h)

theorem pair_pos (h : A.PosDef) {x : Vec ι} (hx : x ≠ 0) : 0 < pair A x x := by
  simpa [pair] using h.dotProduct_mulVec_pos hx

theorem pair_nonneg (h : A.PosDef) (x : Vec ι) : 0 ≤ pair A x x := by
  simpa [pair] using h.posSemidef.dotProduct_mulVec_nonneg x

theorem pair_comm (h : Aᵀ = A) (x y : Vec ι) : pair A x y = pair A y x := by
  rw [pair, pair, dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

theorem pair_add_l (x y z : Vec ι) : pair A (x + y) z = pair A x z + pair A y z :=
  add_dotProduct _ _ _

theorem pair_add_r (x y z : Vec ι) : pair A x (y + z) = pair A x y + pair A x z := by
  simp only [pair, mulVec_add, dotProduct_add]

theorem pair_sub_l (x y z : Vec ι) : pair A (x - y) z = pair A x z - pair A y z :=
  sub_dotProduct _ _ _

theorem pair_sub_r (x y z : Vec ι) : pair A x (y - z) = pair A x y - pair A x z := by
  simp only [pair, mulVec_sub, dotProduct_sub]

theorem pair_smul_l (t : ℝ) (x y : Vec ι) : pair A (t • x) y = t * pair A x y := by
  rw [pair, smul_dotProduct, smul_eq_mul, pair]

theorem pair_smul_r (t : ℝ) (x y : Vec ι) : pair A x (t • y) = t * pair A x y := by
  rw [pair, mulVec_smul, dotProduct_smul, smul_eq_mul, pair]

theorem energy_add (h : Aᵀ = A) (x y : Vec ι) :
    energy (x + y) A = energy x A + energy y A + 2 * pair A x y := by
  simp only [energy, pair_add_l, pair_add_r, pair_comm h y x]
  ring

theorem energy_congr (T : Sq ι) (v : Vec ι) :
    energy v (Tᵀ * A * T) = energy (T *ᵥ v) A := by
  simp only [energy, pair, ← mulVec_mulVec, dotProduct_mulVec _ Tᵀ, vecMul_transpose]

variable [DecidableEq ι]

def axis (i : ι) : Vec ι := Pi.single i 1

omit [Fintype ι] in
@[simp] theorem axis_apply (i : ι) : axis i i = 1 := by simp [axis]
omit [Fintype ι] in
@[simp] theorem axis_ne (i : ι) : axis i ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

@[simp] theorem pair_axis (A : Sq ι) (i j : ι) : pair A (axis i) (axis j) = A i j := by
  simp [pair, axis, mulVec_single, single_dotProduct]

@[simp] theorem energy_axis (A : Sq ι) (i : ι) : energy (axis i) A = A i i :=
  pair_axis _ _ _

theorem det_unit (h : A.PosDef) : IsUnit A.det := (isUnit_iff_isUnit_det A).mp h.isUnit

end Pair

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The unknown is a matrix in fixed marked coordinates. -/
def model (ι : Type) [Fintype ι] [DecidableEq ι] : Set (Form ι) :=
  {G | G.PosDef ∧ G ∈ symplecticGroup ι ℝ}

theorem model_iff {G : Form ι} : G ∈ model ι ↔ G.PosDef ∧ G * J ι ℝ * G = J ι ℝ := by
  unfold model
  simp only [mem_ofPred_eq, SymplecticGroup.mem_iff]
  exact and_congr_right fun h => by rw [symmetric h]

theorem model_one : (1 : Form ι) ∈ model ι :=
  ⟨PosDef.one, (symplecticGroup ι ℝ).one_mem⟩

theorem model_closed : IsClosed (model ι) := by
  have h : model ι = {G : Form ι | G.PosSemidef} ∩ {G | G * J ι ℝ * Gᵀ = J ι ℝ} := by
    ext G
    refine ⟨fun hg => ⟨hg.1.posSemidef, hg.2⟩, fun hg => ⟨?_, hg.2⟩⟩
    exact hg.1.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det G).mpr
      (SymplecticGroup.symplectic_det hg.2))
  rw [h]
  exact isClosed_setOfPred_posSemidef.inter (isClosed_eq (by fun_prop) continuous_const)

def assemble (A S : Sq ι) : Form ι :=
  fromBlocks A (A * S) (S * A) (A⁻¹ + S * A * S)

def shear (G : Form ι) := G.toBlocks₁₁⁻¹ * G.toBlocks₁₂

theorem assemble_model {A S : Sq ι} (hA : A.PosDef) (hS : Sᵀ = S) :
    assemble A S ∈ model ι := by
  have hu := det_unit hA
  have ha := symmetric hA
  have hb : (A * S)ᴴ = S * A := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hS, ha]
  have hs : (assemble A S)ᵀ = assemble A S := by
    simp only [assemble, fromBlocks_transpose, transpose_mul, transpose_add,
      transpose_nonsing_inv, hS, ha, Matrix.mul_assoc]
  have hj : assemble A S ∈ symplecticGroup ι ℝ := by
    rw [SymplecticGroup.mem_iff, hs, assemble, J, fromBlocks_multiply, fromBlocks_multiply]
    simp only [fromBlocks_inj, Matrix.mul_zero, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_one, zero_add, add_zero, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hu,
      Matrix.nonsing_inv_mul A hu,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    constructor
    · abel
    refine ⟨?_, ?_, ?_⟩ <;> abel
  refine ⟨?_, hj⟩
  have hp : (assemble A S).PosSemidef := by
    let := hA.isUnit.invertible
    have ht := Matrix.PosDef.fromBlocks₁₁ (A * S) (A⁻¹ + S * A * S) hA
    rw [hb, Matrix.mul_assoc (S * A) A⁻¹, nonsing_inv_mul_cancel_left _ _ hu,
      add_sub_cancel_right] at ht
    exact ht.mpr hA.inv.posSemidef
  exact hp.posDef_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (SymplecticGroup.symplectic_det hj))

theorem leading_pos {G : Form ι} (h : G ∈ model ι) : G.toBlocks₁₁.PosDef :=
  h.1.submatrix Sum.inl_injective

theorem shear_assemble {A : Sq ι} (h : A.PosDef) (S : Sq ι) : shear (assemble A S) = S :=
  nonsing_inv_mul_cancel_left A S (det_unit h)

theorem decompose {G : Form ι} (h : G ∈ model ι) :
    (shear G)ᵀ = shear G ∧ assemble G.toBlocks₁₁ (shear G) = G := by
  let A := G.toBlocks₁₁
  let B := G.toBlocks₁₂
  let C := G.toBlocks₂₂
  have hA : A.PosDef := leading_pos h
  have hu := det_unit hA
  have hB : G.toBlocks₂₁ = Bᵀ := by
    ext i j
    exact entry_symm h.1 (.inl j) (.inr i)
  have hG : fromBlocks A B Bᵀ C = G := by rw [← hB]; exact fromBlocks_toBlocks G
  have hj := (model_iff.mp h).2
  rw [← hG, J, fromBlocks_multiply, fromBlocks_multiply] at hj
  simp only [fromBlocks_inj, Matrix.mul_zero, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_one, zero_add, add_zero] at hj
  have h₁ : B * A = A * Bᵀ := by rw [← sub_eq_zero, sub_eq_add_neg]; exact hj.1
  have h₂ : A * C = 1 + B * B := by
    have h' := hj.2.1
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add] at h'
    rw [h']
    abel
  let S := A⁻¹ * B
  have hleft : A * S = B := mul_nonsing_inv_cancel_left _ _ hu
  have hright : S * A = Bᵀ := by
    rw [show S = A⁻¹ * B from rfl, Matrix.mul_assoc, h₁, nonsing_inv_mul_cancel_left _ _ hu]
  have hsym : Sᵀ = S := by
    apply hA.isUnit.mul_left_cancel
    rw [hleft, ← symmetric hA, ← transpose_mul, hright, transpose_transpose]
  have hc : A⁻¹ + S * A * S = C := by
    apply hA.isUnit.mul_left_cancel
    rw [Matrix.mul_add, mul_nonsing_inv _ hu, ← Matrix.mul_assoc A (S * A) S,
      ← Matrix.mul_assoc A S A, hleft, Matrix.mul_assoc B A S, hleft, h₂]
  refine ⟨hsym, ?_⟩
  change fromBlocks A (A * S) (S * A) (A⁻¹ + S * A * S) = G
  rw [hc, hleft, hright, hG]

end SymplecticTomography

