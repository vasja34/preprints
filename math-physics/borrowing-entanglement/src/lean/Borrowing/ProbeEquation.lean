module

public import Borrowing.SmoothFreezing

@[expose] public section

/-! Aligned lists satisfy the Stein identity for the semicircle law after the cosine change. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {b P x y C : ℝ} {f g : ℝ → ℝ}

def trigMoment (b : ℝ) (u : Fin n → ℝ) (k : ℕ) :=
  mean u (fun x => coordinate (phase b x)^k)

theorem probe_displacement (k : ℕ) (hb : 4 ≤ b) {u v : Fin n → ℝ}
    (hu : ∑ i, u i^2 = 1) (P : ℝ) :
    |drift b u v (probe k ∘ phase b) + 2*P*trigMoment b u (k+1)| ≤
      2*lengthOf (displacement b P u v) := by
  let a := fun i => u i * probe k (phase b (info (u i)))
  have ha : lengthOf a ≤ 1 := by
    obtain ⟨C,hC⟩ := phase_probes k
    apply (sq_le_sq₀ (length_nonneg _) zero_le_one).mp
    rw [length_sq,one_pow,← hu]
    apply sum_le_sum
    intro i _
    have he := pow_le_pow_left₀ (abs_nonneg _) (hC.bounded (phase b (info (u i)))) 2
    rw [sq_abs,one_pow] at he
    dsimp only [a]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) he
  have he : drift b u v (probe k ∘ phase b) + 2*P*trigMoment b u (k+1) =
      2*∑ i, a i*displacement b P u v i := by
    simp only [drift,trigMoment,mean,displacement,mul_sum,← sum_add_distrib,Function.comp_apply,a]
    apply sum_congr rfl
    intro i _
    linear_combination 2*P*u i^2 * probe_test k hb (info_pos hu i)
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((length_cauchy a _).trans
    (mul_le_of_le_one_left (length_nonneg _) ha)) (by norm_num)

theorem coordinate_power (k : ℕ) (x y : ℝ) :
    |coordinate y^k-coordinate x^k| ≤ k*|y-x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,show coordinate y^k*coordinate y-coordinate x^k*coordinate x =
      coordinate y^k*(coordinate y-coordinate x) + coordinate x*(coordinate y^k-coordinate x^k) by ring]
    apply (abs_add_le _ _).trans
    have hh : |coordinate y^k| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (coord_bound _)
    linarith only [(mass_factor (t:=coordinate y-coordinate x) hh).trans (coord_change x y),
      (mass_factor (t:=coordinate y^k-coordinate x^k) (coord_bound x)).trans ih]

theorem trig_product (k : ℕ) (hb : 4 ≤ b) (w : Catalyst n) (r : Spectrum m) :
    b*|trigMoment b (branch w r) k - trigMoment b w k| ≤ k*m := by
  have hp : 0 < b := by linarith
  unfold trigMoment
  rw [mean_diff]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
  rw [mul_sum]
  refine (sum_le_sum (g:=fun i => ∑ _ : Fin m, w i^2*k) fun i _ => ?_).trans ?_
  · apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have hr := r.nonneg j
    have he := phase_change hb (info (w i)) (info (w i) + -log (r j))
    rw [add_sub_cancel_left,abs_of_nonneg (info_nonneg hr (r.le_one _))] at he
    rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) hr)]
    have hv := coordinate_power k (phase b (info (w i))) (phase b (info (w i)+ -log (r j)))
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ b*w i^2*r j by positivity),
      mul_le_mul_of_nonneg_left he (show 0 ≤ w i^2*r j*k by positivity),
      mul_le_mul_of_nonneg_left (info_weight hr (r.le_one _)) (show 0 ≤ w i^2*k by positivity)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← sum_mul,w.unit]
  exact le_of_eq (by ring)


theorem smooth_drift (hf : PhaseProbe f g C) (hb : 4 ≤ b) (hn : 0 < n)
    (hl : b^2 = log n) (w : Catalyst n) (r p : Spectrum m) :
    b*|signedRate r p*mean w (g ∘ phase b)-drift b (branch w r) (branch w p) (f ∘ phase b)| ≤
      512*m*C+9*(b^2*cost w r p)^2+8*C*(b^2*cost w r p) := by
  have h1 := smooth_difference hf hb hn hl w r p
  have h2 := smooth_freeze hf hb (branch_unit w r) (branch_nonneg w r) (branch_nonneg w p)
  rw [show lengthOf (fun i => branch w p i-branch w r i) = cost w r p from cost_symm w p r] at h2
  have hmul (x : ℝ) : b*|x| = |b*x| := by rw [abs_mul,abs_of_pos (by linarith : 0 < b)]
  rw [hmul] at h1 h2 ⊢
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]

theorem trig_speed (k : ℕ) (w : Catalyst n) (b : ℝ) :
    mean w (speed k ∘ phase b) + 2*trigMoment b w (k+1) =
      ((k:ℝ)+3)*trigMoment b w (k+1)-k*trigMoment b w (k-1) := by
  simp only [mean,speed,trigMoment,Function.comp_apply,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

def probeBound (m k : ℕ) (P C Y : ℝ) :=
  512*m*C+9*Y^2+8*C*Y+2*|P| * ((k:ℝ)+1)*m

def stein (b : ℝ) (w : Catalyst n) (k : ℕ) :=
  ((k:ℝ)+3)*trigMoment b w (k+1)-k*trigMoment b w (k-1)

theorem stein_estimate {k : ℕ} (hf : PhaseProbe (probe k) (speed k) C)
    (hb : 4 ≤ b) (hn : 0 < n) (hl : b^2 = log n) (w : Catalyst n) (r p : Spectrum m) :
    |signedRate r p*stein b w k| ≤
    probeBound m k (signedRate r p) C (log n*cost w r p)/b + 2*alignmentError b w r p := by
  have hp : 0 < b := by linarith
  have h1 := smooth_drift hf hb hn hl w r p
  have h2 := probe_displacement k hb (v:=branch w p) (branch_unit w r) (signedRate r p)
  have ht : b*|2*signedRate r p*(trigMoment b (branch w r) (k+1)-trigMoment b w (k+1))| ≤
      2*|signedRate r p| * ((k:ℝ)+1)*m := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh := trig_product (k+1) hb w r
    rw [Nat.cast_succ] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg (signedRate r p))]
  have hmul (x : ℝ) : b*|x| = |b*x| := by rw [abs_mul,abs_of_pos hp]
  unfold stein probeBound alignmentError
  rw [← trig_speed,← sub_le_iff_le_add,le_div_iff₀' hp,mul_sub,hmul,← hl]
  have h3 := mul_le_mul_of_nonneg_left h2 hp.le
  rw [hmul] at h1 ht h3
  rw [sub_le_iff_le_add]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h3).1,
    (abs_le.mp h3).2,(abs_le.mp ht).1,(abs_le.mp ht).2]

end Borrowing
