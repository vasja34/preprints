module

public import HiddenSigns.Masks

@[expose] public section
noncomputable section
namespace HiddenSigns


def moment : ℕ → ℝ → ℝ → ℝ
  | 0, x, _ => 1 + x
  | n+1, x, r => (moment n x r + r * moment n (-x) r)/2

def coin : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (coin n (fun v => f (false::v)) + coin n (fun v => f (true::v)))/2

def weight : List Bool → ℕ
  | [] => 0
  | b :: u => (if b then 1 else 0) + weight u

theorem coin_scale (n : ℕ) (r : ℝ) (f : List Bool → ℝ) :
    coin n (fun u => r*f u) = r*coin n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [coin,coin,ih,ih]
    ring

theorem moment_mask (m : ℕ) (x r : ℝ) :
    coin m (fun u => (1+x*parity u) * r ^ weight u) = moment m x r := by
  induction m generalizing x with
  | zero => simp [coin,parity,weight,moment]
  | succ m ih =>
    rw [coin,moment]
    have t (u : List Bool) : (1+x*parity (true::u))*r^weight (true::u) =
        r*((1+ -x*parity u)*r^weight u) := by
      simp [weight,parity,pow_add]
      ring
    simp only [t,coin_scale,ih]
    simp [weight,parity,ih]

theorem moment_formula (m : ℕ) (x r : ℝ) :
    moment m x r = ((1+r)/2)^m + x*((1-r)/2)^m := by
  induction m generalizing x with
  | zero => simp [moment]
  | succ m ih =>
    rw [moment,ih,ih,pow_succ,pow_succ]
    ring

def rate (m : ℕ) := (3/4:ℝ)^m
def offset (m : ℕ) := (1/4:ℝ)^m

theorem multiplier (m : ℕ) (x : ℝ) :
    coin m (fun u => (1+x*parity u) * (-1/2) ^ weight u) = offset m + rate m * x := by
  rw [moment_mask,moment_formula]
  unfold offset rate
  norm_num
  ring

theorem change_letter (v : Fin 3 → ℝ) (c : v 0 + v 1 + v 2 = 0) (p : Fin 3) :
    (v (p+1)+v (p+2))/2 = (-1/2)*v p := by
  fin_cases p <;> norm_num <;> linarith

def leftGap (m : ℕ) := 4 * rate m / (10 + 8*offset m)
def allGap (m : ℕ) := 3 * (rate m-offset m) / (2*(4+rate m-offset m))
def intercept (m : ℕ) := (1+8*offset m)/9

theorem opposite_mix (m : ℕ) (x : ℝ) :
    ((1/9 + 8/9*(offset m+rate m*x)) - intercept m) / (1+intercept m) =
      2*leftGap m*x := by
  unfold intercept leftGap offset rate
  field_simp
  ring

theorem first_nonzero {u y : ℝ} (s : u ≤ 1)
    (renew : y = 2*u/3 + (1+2*u)*y/9) : y = 3*u/(4-u) := by
  rw [eq_div_iff (by linarith : 4-u ≠ 0)]
  linarith

theorem worst_negative (m : ℕ) :
    (1 + 3*(offset m - rate m)/(4-(offset m - rate m)))/2 = 1/2-allGap m := by
  unfold allGap
  rw [show 4-(offset m - rate m) = 4+rate m-offset m by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end HiddenSigns
