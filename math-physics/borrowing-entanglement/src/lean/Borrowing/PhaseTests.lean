module

public import Borrowing.Defect

@[expose] public section

/-! Smooth probes on the same clipped phase as the tangent test. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {b x y C : ℝ} {f g : ℝ → ℝ}

structure PhaseProbe (f g : ℝ → ℝ) (C : ℝ) : Prop where
  large : 1 ≤ C
  bounded : ∀ x, |f x| ≤ 1
  slope : ∀ x, |g x| ≤ C
  change : ∀ x y, |f y-f x| ≤ C*|y-x|
  quadratic : ∀ x y, |f y-f x-(y-x)*g x| ≤ C*(y-x)^2

def coordinate (x : ℝ) := -sin x
def probe (k : ℕ) (x : ℝ) := cos x * coordinate x ^ k
def speed (k : ℕ) (x : ℝ) :=
  ((k:ℝ)+1) * coordinate x ^ (k+1) - k * coordinate x ^ (k-1)

theorem coord_bound (x : ℝ) : |coordinate x| ≤ 1 := by
  rw [coordinate,abs_neg]; exact abs_sin_le_one _

theorem coord_change (x y : ℝ) : |coordinate y-coordinate x| ≤ |y-x| := by
  rw [coordinate,coordinate,neg_sub_neg,abs_sub_comm]
  exact abs_sin_sub_sin_le _ _

theorem mass_factor {a t : ℝ} (ha : |a| ≤ 1) : |a*t| ≤ |t| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

theorem trig_residual (a c u : ℝ) (ha : |a| ≤ 1) (hc : |c| ≤ 1) :
    |a*(cos u-1)+c*(sin u-u)| ≤ 3*u^2 := by
  apply (abs_add_le _ _).trans
  linarith only [(mass_factor (t:=cos u-1) ha).trans (cos_remainder u),
    (mass_factor (t:=sin u-u) hc).trans (sin_remainder u),sq_nonneg u]

theorem coord_quadratic (x y : ℝ) :
    |coordinate y-coordinate x+(y-x)*cos x| ≤ 3*(y-x)^2 := by
  have h := trig_residual (coordinate x) (-cos x) (y-x) (coord_bound x)
    (by rw [abs_neg]; exact abs_cos_le_one _)
  have he : sin y = sin x*cos (y-x)+cos x*sin (y-x) := by
    rw [← sin_add,add_sub_cancel]
  unfold coordinate at h ⊢
  rw [show -sin y - -sin x+(y-x)*cos x =
    -sin x*(cos (y-x)-1)+ -cos x*(sin (y-x)-(y-x)) by linarith only [he]]
  exact h

theorem cosine_probe : PhaseProbe cos coordinate 3 := by
  refine ⟨by norm_num,abs_cos_le_one,fun x => (coord_bound x).trans (by norm_num),?_,?_⟩
  · intro x y
    linarith only [abs_cos_sub_cos_le y x,abs_nonneg (y-x)]
  intro x y
  have he : cos y = cos x*cos (y-x)-sin x*sin (y-x) := by
    rw [← cos_add,add_sub_cancel]
  rw [show cos y-cos x-(y-x)*coordinate x =
      cos x*(cos (y-x)-1)+coordinate x*(sin (y-x)-(y-x)) by
    unfold coordinate; linarith only [he]]
  exact trig_residual _ _ _ (abs_cos_le_one _) (coord_bound _)

theorem step_probe (h : PhaseProbe f g C) :
    PhaseProbe (fun x => f x*coordinate x)
      (fun x => g x*coordinate x-f x*cos x) (2*C+3) := by
  have hc := h.large
  refine ⟨by linarith,fun x => (mass_factor (h.bounded x)).trans (coord_bound x),?_,?_,?_⟩
  · intro x
    apply (abs_sub _ _).trans
    rw [mul_comm (g x)]
    linarith only [(mass_factor (t:=g x) (coord_bound x)).trans (h.slope x),
      (mass_factor (t:=cos x) (h.bounded x)).trans (abs_cos_le_one x),hc]
  · intro x y
    rw [show f y*coordinate y-f x*coordinate x =
      coordinate x*(f y-f x)+f y*(coordinate y-coordinate x) by ring]
    apply (abs_add_le _ _).trans
    linarith only [(mass_factor (t:=f y-f x) (coord_bound x)).trans (h.change x y),
      (mass_factor (t:=coordinate y-coordinate x) (h.bounded y)).trans (coord_change x y),
      mul_le_mul_of_nonneg_right hc (abs_nonneg (y-x)),abs_nonneg (y-x)]
  intro x y
  rw [show f y*coordinate y-f x*coordinate x-(y-x)*(g x*coordinate x-f x*cos x) =
    coordinate x*(f y-f x-(y-x)*g x)+f x*(coordinate y-coordinate x+(y-x)*cos x)+
    (f y-f x)*(coordinate y-coordinate x) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  have hd := mul_le_mul (h.change x y) (coord_change x y) (abs_nonneg _)
    (mul_nonneg (zero_le_one.trans hc) (abs_nonneg _))
  rw [← abs_mul,mul_assoc,← sq,sq_abs] at hd
  linarith only [hd,(mass_factor (t:=f y-f x-(y-x)*g x) (coord_bound x)).trans (h.quadratic x y),
    (mass_factor (t:=coordinate y-coordinate x+(y-x)*cos x) (h.bounded x)).trans (coord_quadratic x y)]


theorem speed_succ (k : ℕ) (x : ℝ) :
    speed (k+1) x = speed k x*coordinate x-probe k x*cos x := by
  have he : cos x^2 = 1 - coordinate x^2 := by
    unfold coordinate; linarith [sin_sq_add_cos_sq x]
  have hh : (k:ℝ)*coordinate x^(k-1)*coordinate x = k*coordinate x^k := by
    cases k with
    | zero => simp
    | succ j => rw [Nat.succ_sub_one,pow_succ _ j,mul_assoc]
  unfold speed probe
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,sub_mul,hh]
  rw [pow_succ _ (k+1),pow_succ _ k]
  linear_combination coordinate x ^ k * he

theorem phase_probes (k : ℕ) : ∃ C, PhaseProbe (probe k) (speed k) C := by
  induction k with
  | zero =>
    refine ⟨3,?_⟩
    have hf : probe 0 = cos := by funext x; simp [probe]
    have hg : speed 0 = coordinate := by funext x; simp [speed]
    rw [hf,hg]; exact cosine_probe
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨2*C+3,?_⟩
    have hf : probe (k+1) = fun x => probe k x*coordinate x := by
      funext x; simp only [probe,pow_succ,mul_assoc]
    rw [hf,funext (speed_succ k)]
    exact step_probe hC

theorem probe_test (k : ℕ) (hb : 4 ≤ b) (hx : 0 ≤ x) :
    test b x * probe k (phase b x) = -coordinate (phase b x) ^ (k+1) := by
  rw [test,tan_eq_sin_div_cos,probe,← mul_assoc,
    div_mul_cancel₀ _ (cos_phase_pos hb hx).ne',pow_succ,coordinate]
  ring

end Borrowing
