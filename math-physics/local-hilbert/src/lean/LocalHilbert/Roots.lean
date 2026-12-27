module

public import LocalHilbert.Spectral

/-! Hilbert--Schmidt coordinates and the finite Powers--Størmer inequalities. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Quantum
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X Y S : Op ι}

abbrev HS (ι : Type) [Fintype ι] := EuclideanSpace ℂ (ι × ι)

def pack (X : Op ι) : HS ι := WithLp.toLp 2 (fun p => X p.2 p.1)

omit [DecidableEq ι] in
theorem pairing (X Y : Op ι) : inner ℝ (pack X) (pack Y) = rt (Xᴴ * Y) := by
  have he (x y : ℂ) : inner ℝ x y = (star x * y).re := by
    rw [mul_comm]
    rfl
  simp only [PiLp.inner_apply,rt,trace,diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    pack,Fintype.sum_prod_type,Complex.re_sum,he]

omit [DecidableEq ι] in
theorem squared (X : Op ι) : ‖pack X‖^2 = rt (Xᴴ * X) := by
  rw [← pairing,real_inner_self_eq_norm_sq]

omit [DecidableEq ι] in
theorem difference (X Y : Op ι) : dist (pack X) (pack Y) = ‖pack (X-Y)‖ := by
  rw [dist_eq_norm]
  rfl

omit [DecidableEq ι] in
theorem telescope (X Y S : Op ι) :
    rt (S * (X*X-Y*Y)) = rt (S*X*(X-Y)) + rt (Y*S*(X-Y)) := by
  simp only [rt,mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re]
  rw [trace_mul_cycle S X Y,trace_mul_cycle S Y Y]
  ring

theorem reverse (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h : (X*X-Y*Y).IsHermitian) :
    dist (pack X) (pack Y)^2 ≤ total h := by
  obtain ⟨B,hB,hc,_,h₁,h₂⟩ := spectral (hX.isHermitian.sub hY.isHermitian)
  apply le_trans _ (variational h hB)
  have h₃ := positive_product h₁ hX
  have h₄ := positive_product h₂ hY
  rw [difference,squared,(hX.isHermitian.sub hY.isHermitian).eq,telescope]
  unfold rt
  rw [trace_mul_cycle B X _,←hc,trace_mul_cycle Y B _,trace_mul_cycle _ Y _]
  simp only [rt,sub_mul,add_mul,mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re] at *
  linarith only [h₃,h₄]
theorem forward (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (nx : rt (X*X) = 1) (ny : rt (Y*Y) = 1) (h : (X*X-Y*Y).IsHermitian) :
    total h ≤ 2 * dist (pack X) (pack Y) := by
  obtain ⟨B,hB,_,he,_⟩ := spectral h
  have hx : ‖pack (X*B)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
    rw [squared,conjTranspose_mul,hX.isHermitian.eq,hB.herm.eq,one_pow,←nx]
    unfold rt
    rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
      hB.square,one_mul]
  have hy : ‖pack (B*Y)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
    rw [squared,conjTranspose_mul,hY.isHermitian.eq,hB.herm.eq,one_pow,
      ← Matrix.mul_assoc,Matrix.mul_assoc Y B B,hB.square,mul_one,ny]
  have h₁ := real_inner_le_norm (pack (X*B)) (pack (X-Y))
  have h₂ := real_inner_le_norm (pack (B*Y)) (pack (X-Y))
  rw [hx,one_mul,pairing,conjTranspose_mul,hX.isHermitian.eq,hB.herm.eq] at h₁
  rw [hy,one_mul,pairing,conjTranspose_mul,hY.isHermitian.eq,hB.herm.eq] at h₂
  rw [←he,telescope,difference,two_mul]
  exact add_le_add h₁ h₂

end LocalHilbert.Quantum
