module

public import FlagResolution.Quadratic
public import FlagResolution.Attain

/-! # Two telescoping logarithms for an arbitrary partition -/

@[expose] public section
noncomputable section
namespace FlagResolution.Design
open Real Finset

def edge (v : ℕ → ℝ) (n i : ℕ) := if i ≤ n then cum (v i) else I
def amount (v : ℕ → ℝ) (n i : ℕ) := edge v n (i+1) - edge v n i
def term (v : ℕ → ℝ) (n i : ℕ) :=
  if i < n then cost Q (v i) (v (i+1)) else Q (v i)

def size (n : ℕ) : ℝ := (n:ℝ)+1
def ideal (n : ℕ) := I/size n
def dispersion (v : ℕ → ℝ) (n : ℕ) :=
  size n * ∑ i ∈ range (n+1), (amount v n i - ideal n)^2

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity
theorem ideal_pos (n : ℕ) : 0 < ideal n := div_pos calibration_pos (size_pos n)
theorem ideal_scale (n : ℕ) : size n * ideal n = I := mul_div_cancel₀ _ (size_pos n).ne'

theorem dispersion_nn (v : ℕ → ℝ) (n : ℕ) : 0 ≤ dispersion v n :=
  mul_nonneg (size_pos _).le (sum_nonneg fun _ _ => sq_nonneg _)

variable {v : ℕ → ℝ} {n : ℕ}

theorem start (g : Mesh v n) : edge v n 0 = 0 := by simp [edge,g.start,cum_zero]
theorem finish (v : ℕ → ℝ) (n : ℕ) : edge v n (n+1) = I := by simp [edge]
theorem total (g : Mesh v n) : ∑ i ∈ range (n+1), amount v n i = I := by
  unfold amount
  rw [sum_range_sub,start g,finish,sub_zero]

theorem prices (v : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range (n+1), term v n i = bill Q v n := by
  rw [sum_range_succ,bill]
  congr 1
  · exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  · simp [term]

theorem cell (g : Mesh v n) {i : ℕ} (hi : i ∈ range (n+1)) :
    Calibration (amount v n i) (term v n i) (edge v n (i+1)) (I-edge v n i) := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) with l | rfl
  · rw [amount,term,ite_eq_left l,edge,ite_eq_left (show i+1 ≤ n from l),edge,ite_eq_left l.le]
    exact ordinary (g.nn l.le) (g.inc i l)
  · rw [amount,term,ite_eq_right (lt_irrefl i),finish,edge,ite_eq_left le_rfl]
    exact terminal (g.nn le_rfl)

theorem log_step {a b : ℝ} (l : 0 < a) (r : 0 < b) :
    (b-a)/b ≤ log b - log a := by
  have e := log_le_sub_one_of_pos (div_pos l r)
  rw [log_div l.ne' r.ne'] at e
  rw [sub_div,div_self r.ne']
  linarith

def pot (e t : ℝ) := log (e+t) - log (e+(I-t))

theorem value {x y e W : ℝ} (he : 0 < e)
    (p : Calibration (y-x) W y (I-x)) :
    Calibration.fee (y-x) y (I-x) e ≤ 588*e^2*(pot e y - pot e x) := by
  have a : 0 ≤ x := by linarith [p.left]
  have b : 0 ≤ I-y := by linarith [p.right]
  have c := p.pos.trans_le p.left
  have d := p.pos.trans_le p.right
  unfold Calibration.fee pot
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have l := log_step (show 0 < e+x by positivity) (show 0 < e+y by positivity)
  have r := log_step (show 0 < e+(I-y) by positivity) (show 0 < e+(I-x) by positivity)
  rw [show e+y-(e+x)=y-x by ring] at l
  rw [show e+(I-x)-(e+(I-y))=y-x by ring] at r
  linarith

theorem pot_span (n : ℕ) :
    pot (ideal n) I - pot (ideal n) 0 = 2*log (size n + 1) := by
  have a := ideal_pos n
  have b := size_pos n
  have k : ideal n + I = (size n+1)*ideal n := by rw [add_mul,ideal_scale,one_mul,add_comm]
  unfold pot
  rw [sub_self,sub_zero,add_zero,k,log_mul (by positivity) a.ne']
  ring

end FlagResolution.Design
