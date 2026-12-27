import SymplecticTomography.Stability

/-! Report the same fixed list both in integer units and per unit direction. -/
noncomputable section
open Matrix Real

namespace SymplecticTomography.Certificate

variable {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ] [LinearOrder ι]
  {V : μ → Label ι} {T : Matrix κ μ ℝ} {H : Sq μ} {w : Vec μ}

def unitDirections (V : μ → Label ι) : μ → Label ι :=
  fun i => (√(normSq (V i)))⁻¹ • V i

omit [Fintype μ] [LinearOrder ι] in
theorem norm_units (V : μ → Label ι) (i : μ) (hw : 0 < normSq (V i)) :
    normSq (unitDirections V i) = 1 := by
  have he : ∀ (c : ℝ) (v : Label ι), normSq (c • v) = c^2 * normSq v := by
    intros; simp only [normSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [unitDirections, he, inv_pow, sq_sqrt hw.le, inv_mul_cancel₀ hw.ne']

omit [Fintype μ] [LinearOrder ι] in
theorem values_unitDirections (V : μ → Label ι) (G : Form ι) (i : μ) :
    values (unitDirections V) G i = values V G i / normSq (V i) := by
  rw [values, unitDirections, energy, pair_smul_l, pair_smul_r, ← mul_assoc, ← sq,
    inv_pow, sq_sqrt (norm_nonneg _), div_eq_mul_inv, mul_comm]
  rfl

variable [DecidableEq μ]

theorem M_normal (hw : ∀ i, w i = normSq (V i)) :
    M (unitDirections V) = diagonal w⁻¹ * M V * diagonal w⁻¹ := by
  ext i j
  rw [mul_diagonal, diagonal_mul, Pi.inv_apply, Pi.inv_apply,hw,hw]
  simp only [M,of_apply,unitDirections,pair_smul_l,pair_smul_r,
    mul_pow,inv_pow,sq_sqrt (norm_nonneg _)]
  ring

omit [LinearOrder ι] in
theorem N_normal (hw : ∀ i, w i = normSq (V i)) :
    N (unitDirections V) = diagonal w⁻¹ * N V * diagonal w⁻¹ := by
  ext i j
  rw [mul_diagonal, diagonal_mul, Pi.inv_apply, Pi.inv_apply,hw,hw]
  simp only [N,of_apply,unitDirections,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,mul_pow,inv_pow,sq_sqrt (norm_nonneg _)]
  ring

omit [Fintype ι] [LinearOrder ι] in
theorem diag_cancel (hp : ∀ i, 0 < w i) :
    diagonal w * diagonal w⁻¹ = 1 ∧ diagonal w⁻¹ * diagonal w = 1 := by
  constructor <;> rw [diagonal_mul_diagonal] <;> simp [mul_inv_cancel₀ (hp _).ne',
    inv_mul_cancel₀ (hp _).ne']

theorem unit_witness (hw : ∀ i, w i = normSq (V i)) (hp : ∀ i, 0 < w i)
    (ht : witness V T) : witness (unitDirections V) (T * diagonal w) := by
  refine ⟨ht.1, fun s hs => ?_⟩
  obtain ⟨h₁,h₂⟩ := diag_cancel hp
  rw [M_normal hw, transpose_mul, diagonal_transpose]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc T (diagonal w),
    h₁, Matrix.mul_one, Matrix.mul_assoc _ (diagonal w⁻¹), h₂,
    Matrix.mul_one]
  exact ht.2 s hs

def weighted (w : Vec μ) (H : Sq μ) := diagonal w * H * diagonal w

theorem unit_inverse (hw : ∀ i, w i = normSq (V i)) (hp : ∀ i, 0 < w i)
    (hi : M V * H = 1) : M (unitDirections V) * weighted w H = 1 := by
  obtain ⟨h₁,h₂⟩ := diag_cancel hp
  rw [weighted,M_normal hw]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (diagonal w⁻¹),h₂,Matrix.mul_one,Matrix.mul_assoc _ (M V),hi,
    Matrix.mul_one,h₂]

omit [Fintype ι] [LinearOrder ι] in
theorem weighted_symm (w : Vec μ) (hs : Hᵀ = H) : (weighted w H)ᵀ = weighted w H := by
  simp only [weighted,transpose_mul,diagonal_transpose,hs,Matrix.mul_assoc]

omit [LinearOrder ι] in
theorem unit_trace_id (hw : ∀ i, w i = normSq (V i)) (hp : ∀ i, 0 < w i) (H : Sq μ) :
    weighted w H * N (unitDirections V) = diagonal w * H * N V * diagonal w⁻¹ := by
  rw [weighted,N_normal hw]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (diagonal w), (diag_cancel hp).1,Matrix.mul_one]

omit [LinearOrder ι] in
theorem unit_rho (hw : ∀ i, w i = normSq (V i)) (hp : ∀ i, 0 < w i) (H : Sq μ) :
    rho (unitDirections V) (weighted w H) = rho V H := by
  rw [rho, rho, unit_trace_id hw hp, trace_mul_cycle]
  simp only [← Matrix.mul_assoc, (diag_cancel hp).2,Matrix.one_mul]

omit [LinearOrder ι] in
theorem unit_alpha (hw : ∀ i, w i = normSq (V i)) (hp : ∀ i, 0 < w i) (H : Sq μ) :
    weighted w H * N (unitDirections V) * weighted w H = weighted w (H * N V * H) := by
  rw [unit_trace_id hw hp, weighted,weighted]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (diagonal w⁻¹), (diag_cancel hp).2, Matrix.mul_one]

end SymplecticTomography.Certificate
