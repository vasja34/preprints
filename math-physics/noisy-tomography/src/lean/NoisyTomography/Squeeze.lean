import NoisyTomography.ScaleSearch

/-! Two pure one-mode tables. The exceptional scales for each fixed label are finite. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

abbrev OneMode := Fin 1
abbrev Arrow := Label OneMode
def hor (v : Arrow) := v (.inl 0)
def ver (v : Arrow) := v (.inr 0)

def squeezed (s : ℝ) : Form OneMode := stretch (fun _ => √s) 1
def reading (s : ℝ) (v : Arrow) := tailRank (energy v (squeezed s))

variable {s f a b : ℝ} {v : Arrow}

theorem squeezed_model (hs : 0 < s) : squeezed s ∈ model OneMode :=
  stretch_model (fun _ => Real.sqrt_pos.mpr hs) model_one

theorem squeezed_energy (hs : 0 < s) (v : Arrow) :
    energy v (squeezed s) = s * hor v^2 + ver v^2/s := by
  simp only [squeezed,stretch,diagonal_transpose,Matrix.mul_one,diagonal_mul_diagonal,energy,
    pair,dotProduct,mulVec_diagonal,Fintype.sum_sum_type,factors,Sum.elim_inl,Sum.elim_inr,
    hor,ver,OneMode,Fin.sum_univ_one]
  rw [← sq,← sq,inv_pow,Real.sq_sqrt hs.le]
  ring

theorem first_energy (hs : 0 < s) :
    energy (axis (.inl 0)) (squeezed s) = s := by
  rw [squeezed_energy hs]
  simp [hor,ver,axis]

theorem reading_cont (hs : 0 < s) (v : Arrow) : ContinuousAt (fun t => reading t v) s := by
  by_cases h : v = 0
  · subst v
    simp [reading,energy,pair]
    exact continuousAt_const
  have e : ContinuousAt (fun t => energy v (squeezed t)) s := by
    apply ContinuousAt.congr (f := fun t => t * hor v^2 + ver v^2/t)
      (by have := hs.ne'; fun_prop)
    exact (eventually_gt_nhds hs).mono fun t ht => (squeezed_energy ht v).symm
  have p : 0 < energy v (squeezed s) := pair_pos (squeezed_model hs).1 h
  have c := Phi_continuous.continuousAt.comp (e.sqrt.inv₀ (Real.sqrt_pos.mpr p).ne')
  apply ContinuousAt.congr ((continuousAt_const (y := (1:ℝ))).sub c)
  filter_upwards [e.eventually (lt_mem_nhds p)] with t ht
  symm
  change tailRank (energy v (squeezed t)) = 1-Phi (√(energy v (squeezed t)))⁻¹
  rw [tailRank,ite_eq_left (show 0 < energy v (squeezed t) from ht)]

theorem shift_upper (hf : 1 < f) (ha : 0 < a) (hb : 0 < b) (h : b ≤ f^2*a)
    (he : b = f^2*a → peak f ^ 2 * b ≠ 1) :
    tailRank b - tailRank a < contrast f := by
  have fp : 0 < f := by linarith
  have p := inv_pos.mpr (Real.sqrt_pos.mpr hb)
  have e : f*(√b)⁻¹ = (√(b/f^2))⁻¹ := by
    rw [Real.sqrt_div hb.le,Real.sqrt_sq fp.le,inv_div,div_eq_mul_inv]
  rw [tailRank,ite_eq_left hb,tailRank,ite_eq_left ha]
  rcases h.lt_or_eq with lt|eq
  · have r := (div_lt_iff₀ (sq_pos_of_pos fp)).mpr
      (show b < a*f^2 by linarith only [lt])
    have b1 := Phi_strict (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_lt_sqrt (by positivity) r))
    simp only [one_div] at b1
    have u := separation hf p
    rw [shift,e] at u
    linarith only [u,b1]
  · have ne : (√b)⁻¹ ≠ peak f := by
      intro c
      apply he eq
      rw [← c,inv_pow,Real.sq_sqrt hb.le,inv_mul_cancel₀ hb.ne']
    have u := below_peak hf p ne
    rw [shift,e,show b/f^2 = a by rw [eq]; field_simp] at u
    linarith only [u]

def exceptionH (f : ℝ) (v : Arrow) := 1/(peak f ^ 2 * f^2 * hor v^2)
def exceptionV (f : ℝ) (v : Arrow) := peak f ^ 2 * ver v^2

theorem avoid_pair (hf : 1 < f) (hs : 0 < s)
    (hh : s ≠ exceptionH f v) (hv : s ≠ exceptionV f v) :
    |reading (f^2*s) v - reading s v| < contrast f := by
  by_cases e : v = 0
  · subst v
    simpa [reading,energy,pair] using contrast_pos hf
  have fp : 0 < f := by linarith
  have fst : 0 < f^2*s := by positivity
  have x : 0 < energy v (squeezed s) := pair_pos (squeezed_model hs).1 e
  have y : 0 < energy v (squeezed (f^2*s)) := pair_pos (squeezed_model fst).1 e
  have h1 : 0 < f^2 - (f^2)⁻¹ := by
    have p : 1 < f^2 := by nlinarith
    linarith [inv_lt_one_of_one_lt₀ p]
  have h2 : 0 < (f^2)^2-1 := by nlinarith [show 1 < f^2 by nlinarith]
  have d1 : f^2 * energy v (squeezed s) - energy v (squeezed (f^2*s)) =
      (f^2-(f^2)⁻¹) * (ver v ^ 2/s) := by
    rw [squeezed_energy hs,squeezed_energy fst]
    field_simp
    ring
  have d2 : f^2 * energy v (squeezed (f^2*s)) - energy v (squeezed s) =
      ((f^2)^2-1) * (s*hor v^2) := by
    rw [squeezed_energy hs,squeezed_energy fst]
    field_simp
    ring
  rw [reading,reading,abs_lt]
  constructor
  · rw [neg_lt,neg_sub]
    apply shift_upper hf y x (sub_nonneg.mp (d2.symm ▸ mul_nonneg h2.le (by positivity)))
    intro he c
    rw [he,sub_self] at d2
    have hz := (mul_eq_zero.mp d2.symm).resolve_left h2.ne'
    rw [squeezed_energy hs,hz,zero_add,← mul_div_assoc] at c
    exact hv (eq_comm.mp ((div_eq_one_iff_eq hs.ne').mp c))
  · apply shift_upper hf x y (sub_nonneg.mp (d1.symm ▸ mul_nonneg h1.le (by positivity)))
    intro he c
    rw [he,sub_self] at d1
    have hz := (mul_eq_zero.mp d1.symm).resolve_left h1.ne'
    rw [he,squeezed_energy hs,hz,add_zero] at c
    have eq : s * (peak f^2*f^2*hor v^2) = 1 := by linarith only [c]
    exact hh ((eq_div_iff (right_ne_zero_of_mul_eq_one eq)).mpr eq)

end NoisyTomography
