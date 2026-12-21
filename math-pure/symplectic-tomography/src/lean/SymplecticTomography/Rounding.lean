import SymplecticTomography.IntegerBridge

/-! The rounded numbers are upper bounds. Neither floating-point arithmetic
nor a comparison between optimal constants enters the argument. -/
noncomputable section
open Matrix
namespace SymplecticTomography.Certificate.IntegerTest

variable {g n : ℕ} {f : ℤ} {v : Fin n → Grid (Phase (Fin g))} {P : Table n n}

def cap (w : Rounding) := ((w.a : ℝ) + w.c) / 1000000

theorem rounding_sound {V : Fin n → Label (Fin g)} {H : Sq (Fin n)}
    {r a b : ℤ} {w : Rounding} (hf : 0 < f)
    (hr : (r : ℝ) = rho V H * f)
    (ha : (a : ℝ) = trace (H * N V * H) * (f : ℝ)^2)
    (hb : (b : ℝ) = froSq H * (f : ℝ)^2)
    (h : rounding f r a b w = true) : bounds V H (cap w) := by
  simp only [rounding, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  have hf' : 0 < (f : ℝ) := by exact_mod_cast hf
  have ha' : (a : ℝ) * 1000000^2 ≤ ((w.a : ℝ) * f)^2 := by exact_mod_cast h₄
  have hb' : (b : ℝ) * 1000000000000^2 ≤ ((w.b : ℝ) * f)^2 := by exact_mod_cast h₅
  have hr' : (r : ℝ) * w.b ≤ (w.c : ℝ)^2 * f := by exact_mod_cast h₆
  rw [ha,mul_pow] at ha'
  rw [hb,mul_pow] at hb'
  rw [hr] at hr'
  refine ⟨(w.a : ℝ)/1000000, (w.b : ℝ)/1000000000000, (w.c : ℝ)/1000000,
    by positivity,by positivity,by positivity,?_,?_,?_,by rw [cap,add_div]⟩
  · rw [div_pow,le_div_iff₀ (by norm_num)]
    apply le_of_mul_le_mul_right _ (pow_pos hf' 2)
    linarith only [ha']
  · rw [div_pow,le_div_iff₀ (by norm_num)]
    apply le_of_mul_le_mul_right _ (pow_pos hf' 2)
    linarith only [hb']
  · rw [← mul_div_assoc,div_pow,show (1000000 : ℝ)^2 = 1000000000000 by norm_num,
      div_le_div_iff_of_pos_right (by norm_num)]
    apply le_of_mul_le_mul_right _ hf'
    linarith only [hr']

theorem integer_rho {H : Sq (Fin n)} (he : liftZ P = (f : ℝ) • H) (v : Fin n → Grid (Phase (Fin g))) :
    ((-(g : ℤ) * f - ztrace (mul P (plain v)) : ℤ) : ℝ) =
      rho (fun i => realLabel (v i)) H * f := by
  rw [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_natCast,trace_eq,mul_eq,plain_eq,he,
    Matrix.smul_mul,trace_smul,smul_eq_mul,rho,Fintype.card_fin]
  ring

theorem integer_alpha {H : Sq (Fin n)} (he : liftZ P = (f : ℝ) • H)
    (v : Fin n → Grid (Phase (Fin g))) :
    liftZ (mul (mul P (plain v)) P) = (f : ℝ)^2 • (H * N (fun i => realLabel (v i)) * H) := by
  rw [mul_eq,mul_eq,plain_eq,he,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,sq]

theorem integer_beta {H : Sq (Fin n)} (he : liftZ P = (f : ℝ) • H) :
    (zsquares P : ℝ) = froSq H * (f : ℝ)^2 := by
  rw [squares_eq,he,froSq,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul, froSq]
  ring

theorem weighted_mul {f : ℝ} (w : Vec (Fin n)) (H : Sq (Fin n)) :
    weighted w (f • H) = f • weighted w H := by
  rw [weighted,Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem raw_sound {H : Sq (Fin n)} {w : Rounding}
    (hf : 0 < f) (he : liftZ P = (f : ℝ) • H)
    (h : rounding f (-(g : ℤ) * f - ztrace (mul P (plain v)))
        (ztrace (mul (mul P (plain v)) P)) (zsquares P) w = true) :
    bounds (fun i => realLabel (v i)) H (cap w) := by
  refine rounding_sound hf (integer_rho he v) ?_ (integer_beta he) h
  rw [trace_eq,integer_alpha he,trace_smul,smul_eq_mul,mul_comm]

theorem unit_sound {H : Sq (Fin n)} {w : Rounding}
    (hf : 0 < f) (he : liftZ P = (f : ℝ) • H) (hp : ∀ i, 0 < liftRow (weight v) i)
    (h : rounding f (-(g : ℤ) * f - ztrace (mul P (plain v)))
        (ztrace (zweight (weight v) (mul (mul P (plain v)) P))) (zsquares (zweight (weight v) P))
        w = true) :
    bounds (unitDirections (fun i => realLabel (v i))) (weighted (liftRow (weight v)) H) (cap w) := by
  refine rounding_sound hf ?_ ?_ (integer_beta (by rw [zweight_eq,he,weighted_mul])) h
  · rw [unit_rho (w_eq v) hp,integer_rho he]
  · rw [trace_eq,zweight_eq,integer_alpha he,unit_alpha (w_eq v) hp,weighted_mul,
      trace_smul,smul_eq_mul,mul_comm]

end SymplecticTomography.Certificate.IntegerTest
