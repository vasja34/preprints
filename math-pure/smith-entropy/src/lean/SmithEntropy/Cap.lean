module

public import SmithEntropy.Sharp

@[expose] public section
noncomputable section

/-! Replace the entropy comparison by an exact integer test before any query is made. -/

namespace SmithEntropy

open Real

def cap (p q : ℕ) := (p+q) ^ (2*(p+q)) / (p^(2*p) * q^(2*q))

theorem log_amount {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a+b) * binEntropy (a / (a+b)) =
    (a+b) * log (a+b) - (a * log a + b * log b) := by
  have c : 0 < a+b := by positivity
  have e : 1 - a/(a+b) = b/(a+b) := by field_simp;ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,e, negMulLog_def]
  simp only [log_div ha.ne' c.ne', log_div hb.ne' c.ne']
  field_simp
  ring

theorem below_cap {p q d : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    d ≤ cap p q ↔ log d / ((p:ℝ)+q) ≤ 2 * binEntropy ((p:ℝ)/(p+q)) := by
  rw [cap,Nat.le_div_iff_mul_le (by positivity)]
  have a : (0:ℝ) < p := by exact_mod_cast hp
  have b : (0:ℝ) < q := by exact_mod_cast hq
  have c : (0:ℝ) < d := by exact_mod_cast hd
  rw [← Nat.cast_le (α:=ℝ), Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_add, ←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,div_le_iff₀ (by positivity)]
  have k := log_amount a b
  push_cast
  constructor <;> intro h <;> linarith

theorem cap_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) : 0 < cap p q := by
  apply (below_cap hp hq (by decide : 0 < 1)).mpr
  rw [Nat.cast_one,log_one,zero_div]
  exact mul_nonneg (by norm_num) (binEntropy_nonneg (by positivity)
    (by rw [div_le_iff₀ (by positivity),one_mul]; simp))

theorem cap_equal {m : ℕ} (h : 0 < m) : cap m m = 2 ^ (2*(m+m)) := by
  rw [cap, show m+m = 2*m by omega,mul_pow,show 2*(2*m) = 2*m+2*m by omega,
    pow_add m, Nat.mul_div_cancel _ (by positivity)]

theorem Gluing.integer_criterion {I J G : Type} [AddCommGroup G] [Finite G]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (g : Gluing I J G) :
    g.Passes ↔ Nat.card G ≤ cap (Fintype.card I) (Fintype.card J) := by
  rw [g.criterion,below_cap Fintype.card_pos Fintype.card_pos Nat.card_pos,share,size,Nat.cast_add]

end SmithEntropy
