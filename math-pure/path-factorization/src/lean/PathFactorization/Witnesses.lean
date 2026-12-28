module

public import PathFactorization.Perturb

/-! Reduction to finite message incidences, entropy bounds and the two full lifts.
The ambient competitors are constructed, including the branch selection. -/
@[expose] public section
noncomputable section
namespace PathFactorization.Mask
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open scoped NNReal Classical

variable {E : Type*} [MetricSpace E] [RadialMetricAction E] [IsCompleteCAT0 E]
  {H : Three E} {k : ℝ} {P : Plane H k}

/-- For the reveal branch U and V are the flags of the two augmented reports. -/
structure Reveal (P : Plane H k) where
  Y : E
  X : E
  U : E
  V : E
  entropy : radius Y ^ 2 = 2
  factor : U ⊞₂ V = Y ⊞₂ X
  leftFull : conePairing H.p (Y ⊞₂ X) = conePairing H.p Y + 1
  rightFull : conePairing H.q (Y ⊞₂ X) = conePairing H.q Y + 1
  up : conePairing H.p U = 1
  uq : conePairing H.q U = k
  vp : conePairing H.p V = k
  vq : conePairing H.q V = 1
  kept : conePairing H.d Y = h
  transport : ∀ a b, 0 ≤ b → b ≤ a → conePairing (P.z a b) Y ≤ a+b

/-- The second erasure uses a seven-bit word. The first two margins follow by
refinement. The entropy fields identify the actual quantities on the two cells. -/
structure Erase (P : Plane H k) where
  Y : E
  W : E
  X : E
  total : E
  l : ℝ
  loss : (7 * eta)/2 ≤ l
  top : l ≤ 1
  entropy : radius Y ^ 2 ≤ 3
  up : conePairing H.p Y = 1
  vq : conePairing H.q Y = 1
  product : conePairing X Y = 3-l
  factor : W ⊞₂ X = H.d ⊞₂ total
  shift : conePairing Y (H.d ⊞₂ total) = conePairing Y H.d + radius Y^2
  commonInfo : ℝ
  mutualInfo : ℝ
  shared : commonInfo = radius Y^2 - 3/2 - eta/2
  information : mutualInfo = radius Y^2 - 3/2
  lower : (commonInfo + mutualInfo)/2 ≤ conePairing Y W
  disjoint : ∀ a b, 0 ≤ b → b ≤ a → conePairing (P.z a b) Y = 2*a+b*(1-l)

theorem reveal_probe (R : Reveal P) : Probe P R.Y k h (1 + point k) := by
  refine ⟨by linarith [R.entropy],?_,?_,R.kept.ge,fun a b hb ha h₁ h₂ => ?_⟩
  · have he := matrix_bound H.p R.U R.V
    rw [R.up,R.vp,R.factor,R.leftFull] at he
    linarith
  · have he := matrix_bound H.q R.U R.V
    rw [R.uq,R.vq,R.factor,R.rightFull] at he
    linarith
  exact (R.transport a b hb ha).trans (add_le_add h₁ h₂)

theorem erase_probe (R : Erase P) :
    Probe P R.Y 1 (h-R.l-eta/4) (2 + point k * (1-R.l)) := by
  refine ⟨R.entropy,R.up.ge,R.vq.ge,?_,fun a b hb ha h₁ h₂ => ?_⟩
  · have he := matrix_bound R.Y R.W R.X
    rw [R.factor,R.shift,matrix_identity R.Y R.X,R.product,matrix_identity R.Y H.d] at he
    unfold h
    linarith [R.lower,R.shared,R.information]
  rw [R.disjoint _ _ hb ha]
  linarith [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr R.top)]

theorem finite_improvement (hk : 0 ≤ k) (ht : k ≤ 1/2) (R : Reveal P) (T : Erase P) :
    ∃ z, Demand H z ∧ radius z ^ 2 < base k - saving := by
  rcases le_total (21/50) k with h|h
  · exact improves hk ht (large_gain ht h) (reveal_probe R)
  · exact improves hk ht (small_gain hk h T.loss T.top) (erase_probe T)

/-- The unit variables in the price formula are exactly the normalized reports. -/
theorem price_upper {z : E} (hz : Demand H z) : 0 < depth (list H) ∧
    cost (depth (list H)) ≤ radius z^2 := by
  have hn := (clears_foot (list H) ((demand_iff H z).mp hz)).trans
    ((le_abs_self _).trans (matrix_le_mul z (foot (list H))))
  change 1 ≤ radius z * depth (list H) at hn
  have hd := pos_of_mul_pos_right (zero_lt_one.trans_le hn) (value_nonneg _)
  refine ⟨hd,?_⟩
  rw [cost,div_le_iff₀ (pow_pos hd 2),← mul_pow]
  nlinarith

theorem price_witness (hd : 0 < depth (list H)) :
    ∃ y, Demand H y ∧ radius y ^ 2 = cost (depth (list H)) := by
  let t := (depth (list H)).toNNReal⁻¹
  have ht : (t : ℝ) = (depth (list H))⁻¹ := by
    unfold t
    rw [NNReal.coe_inv,Real.coe_toNNReal _ hd.le]
  refine ⟨t • direction (list H),(demand_iff H _).mpr ?_,?_⟩
  · intro i
    rw [matrix_identity_ideal_ind_rename_bind_data,ht,le_inv_mul_iff₀ hd,mul_one]
    exact direction_clears (list H) hd i
  rw [valuation_identity_distance_under_scaling,ht,unit_direction _ hd,mul_one,inv_pow,cost,one_div]

theorem price_lower {A : E} (ha : H.p ⊞₂ H.q = A) (hn : radius A ^ 2 = 2)
    (hm : radius H.d ^ 2 = h) (hk : conePairing A H.d ≤ 1/2)
    (hd : 0 < depth (list H)) : 7/3 < cost (depth (list H)) := by
  obtain ⟨z,⟨hp,hq,hr⟩,hz⟩ := price_witness hd
  let W := A ⊞₂ (1/2 : ℝ≥0) • H.d
  have hw : radius W ^ 2 ≤ 23/8 := by
    unfold W
    rw [pow_eq_matrix,hn,valuation_identity_distance_under_scaling,mul_pow,hm,
      matrix_identity_cat0_geometry]
    norm_num [h]
    linarith
  have hb := matrix_bound z H.p H.q
  rw [ha,matrix_identity z H.p,matrix_identity z H.q] at hb
  have he := (matrix_bound z A ((1/2 : ℝ≥0) • H.d)).trans
    ((le_abs_self _).trans (matrix_le_mul z W))
  rw [matrix_identity_cat0_geometry,matrix_identity z H.d] at he
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at he
  have hj : 13/5 ≤ radius z * radius W := by linarith [root_bounds.1]
  have hj' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13/5) hj 2
  rw [mul_pow] at hj'
  nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (radius z))]

end PathFactorization.Mask
