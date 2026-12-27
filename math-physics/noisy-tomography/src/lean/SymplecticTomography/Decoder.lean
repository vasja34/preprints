import SymplecticTomography.Columns

/-! An explicit inverse for normalized triangular observations. The squared
denominator is forced by the data. No choice between roots remains. -/

noncomputable section
open Matrix Set

namespace SymplecticTomography

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Sq ι} {I : Finset ι}
    {c : ℝ} {u v z r : Vec ι}

def scale (A : Sq ι) (c : ℝ) (u : Vec ι) := Real.sqrt (c + pair A u u)

def reads (A : Sq ι) (I : Finset ι) (c : ℝ) (u r : Vec ι) :=
  ∀ i ∈ I, (A *ᵥ u) i / scale A c u = r i

def numerator (A : Sq ι) (I : Finset ι) (c : ℝ) (z : Vec ι) :=
  c + pair A (residual A I z) (residual A I z)

def recoveredScale (A : Sq ι) (I : Finset ι) (c : ℝ) (z r : Vec ι) :=
  Real.sqrt (numerator A I c z / (1 - radiusSq A I r))

def decodeColumn (A : Sq ι) (I : Finset ι) (c : ℝ) (z r : Vec ι) :=
  residual A I z + recoveredScale A I c z r • liftVec A I r

omit [DecidableEq ι] in
theorem scale_pos (hA : A.PosDef) (hc : 0 < c) (u : Vec ι) : 0 < scale A c u :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hc (pair_nonneg hA u))

omit [DecidableEq ι] in
theorem scale_sq (hA : A.PosDef) (hc : 0 < c) (u : Vec ι) :
    scale A c u ^ 2 = c + pair A u u :=
  Real.sq_sqrt (add_pos_of_pos_of_nonneg hc (pair_nonneg hA u)).le

theorem numerator_pos (hA : A.PosDef) (hc : 0 < c) (I : Finset ι) (z : Vec ι) :
    0 < numerator A I c z := add_pos_of_pos_of_nonneg hc (pair_nonneg hA _)

theorem column_split (hA : A.PosDef) (hc : 0 < c) (ht : ∀ i ∉ I, u i = z i)
    (hr : reads A I c u r) :
    u = residual A I z + scale A c u • liftVec A I r := by
  apply principal_unique hA (I := I)
  · intro i hi
    rw [Pi.add_apply, residual_off _ _ hi, Pi.smul_apply, liftVec, extend_off hi, smul_zero,
      add_zero, ht i hi]
  · intro i hi
    rw [mulVec_add, Pi.add_apply, residual_read hA _ hi, zero_add, mulVec_smul,
      Pi.smul_apply, smul_eq_mul, lift_read hA _ hi, mul_comm]
    exact (div_eq_iff (scale_pos hA hc u).ne').mp (hr i hi)

theorem balance (hA : A.PosDef) (hc : 0 < c) (ht : ∀ i ∉ I, u i = z i)
    (hr : reads A I c u r) :
    scale A c u ^ 2 * (1 - radiusSq A I r) = numerator A I c z := by
  have h := complete_square hA I z r (scale A c u)
  dsimp only at h
  rw [← column_split hA hc ht hr] at h
  unfold numerator
  linarith [scale_sq hA hc u]

theorem compatible (hA : A.PosDef) (hc : 0 < c) (hr : reads A I c u r) :
    radiusSq A I r < 1 := by
  have h := balance hA hc (fun _ _ => rfl) hr
  have hp : 0 < scale A c u ^ 2 * (1 - radiusSq A I r) := h.symm ▸ numerator_pos hA hc I u
  exact sub_pos.mp (pos_of_mul_pos_right hp (sq_nonneg _))

theorem decode_left (hA : A.PosDef) (hc : 0 < c) (ht : ∀ i ∉ I, u i = z i)
    (hr : reads A I c u r) : decodeColumn A I c z r = u := by
  have h := (eq_div_iff (sub_pos.mpr (compatible hA hc hr)).ne').mpr (balance hA hc ht hr)
  rw [decodeColumn, recoveredScale, ← h, Real.sqrt_sq (scale_pos hA hc u).le]
  exact (column_split hA hc ht hr).symm

theorem decode_right (hA : A.PosDef) (hc : 0 < c) (z : Vec ι)
    (hr : radiusSq A I r < 1) :
    let u := decodeColumn A I c z r
    (∀ i ∉ I, u i = z i) ∧ reads A I c u r ∧ scale A c u = recoveredScale A I c z r := by
  let t := recoveredScale A I c z r
  let y := decodeColumn A I c z r
  have hw := div_pos (numerator_pos hA hc I z) (sub_pos.mpr hr)
  have ht : 0 < t := Real.sqrt_pos.mpr hw
  have hts : t ^ 2 * (1 - radiusSq A I r) = numerator A I c z := by
    unfold t recoveredScale
    rw [Real.sq_sqrt hw.le, div_mul_cancel₀ _ (sub_pos.mpr hr).ne']
  have hy : scale A c y = t := by
    apply (sq_eq_sq₀ (scale_pos hA hc y).le ht.le).mp
    have hb : pair A y y = pair A (residual A I z) (residual A I z) + t ^ 2 * radiusSq A I r :=
      complete_square hA I z r t
    unfold numerator at hts
    rw [scale_sq hA hc, hb]
    linarith
  refine ⟨?_, ?_, hy⟩
  · intro i hi
    simp only [decodeColumn, Pi.add_apply, residual_off _ _ hi, Pi.smul_apply, liftVec,
      extend_off hi, smul_zero, add_zero]
  · change reads A I c y r
    intro i hi
    rw [hy, div_eq_iff ht.ne']
    change (A *ᵥ (residual A I z + t • liftVec A I r)) i = _
    rw [mulVec_add, Pi.add_apply, residual_read hA _ hi, zero_add, mulVec_smul,
      Pi.smul_apply, smul_eq_mul, lift_read hA _ hi, mul_comm]

end SymplecticTomography

