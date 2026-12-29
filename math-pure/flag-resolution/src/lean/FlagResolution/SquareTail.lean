module

public import FlagResolution.Mills
public import FlagResolution.Optimal

/-! # A finite choice of levels by squared tail probabilities -/

@[expose] public section
noncomputable section
namespace FlagResolution.Design
open Set Finset

def height (n i : ℕ) := (size n - (i:ℝ))^2/(2*size n^2)
theorem below_size {n i : ℕ} (hi : i ≤ n) : (i:ℝ) < size n := by
  unfold size
  exact_mod_cast (Nat.lt_succ_of_le hi)

theorem room {n i : ℕ} (hi : i ≤ n) : height n i ∈ Ioc (0:ℝ) (1/2) := by
  have p := size_pos n
  have e := sub_pos.mpr (below_size hi)
  unfold height
  refine ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 2*size n^2)).mpr ?_⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

def square (n i : ℕ) :=
  if hi : i ≤ n then (gauss_quantile _ (room hi)).choose else 0

theorem square_value {n i : ℕ} (hi : i ≤ n) : Q (square n i) = height n i := by
  rw [square,dite_eq_left hi]
  exact (gauss_quantile _ (room hi)).choose_spec.2

theorem square_mesh (n : ℕ) : Mesh (square n) n := by
  have z := size_pos n
  constructor
  · apply gaussian_strict.injective
    rw [square_value (Nat.zero_le _),gaussian_half,height,Nat.cast_zero,sub_zero]
    field_simp
  · intro i hi
    apply lt_of_not_ge
    intro bad
    have le := gaussian_strict.antitone bad
    rw [square_value hi,square_value hi.le,height,height,
      div_le_div_iff_of_pos_right (by positivity : 0 < 2*size n^2),Nat.cast_succ] at le
    have e : (i:ℝ)+1 < size n := by simpa using below_size (show i+1 ≤ n from hi)
    nlinarith

theorem square_cell {n i : ℕ} (hi : i < n) :
    cost Q (square n i) (square n (i+1)) ≤ 2/size n^2 := by
  have t := (square_mesh n).inc _ hi
  have k := log_concave_bound t
  have m : Q (square n i) * cost Q (square n i) (square n (i+1)) ≤
      (Q (square n i)-Q (square n (i+1)))^2 := by unfold cost; linarith
  apply le_of_mul_le_mul_left _ (gaussian_pos (square n i))
  apply m.trans
  rw [square_value hi.le,square_value hi,height,height,Nat.cast_succ]
  have e : (i:ℝ)+1 < size n := by simpa using below_size (show i+1 ≤ n from hi)
  have z := size_pos n
  field_simp
  nlinarith

theorem square_bill (n : ℕ) : bill Q (square n) n ≤ 2/size n := by
  have e : ∑ i ∈ range n, cost Q (square n i) (square n (i+1)) ≤
      ∑ _i ∈ range n, 2/size n^2 := sum_le_sum fun _ hi => square_cell (mem_range.mp hi)
  rw [sum_const,card_range,nsmul_eq_mul] at e
  rw [bill,square_value le_rfl,height,show size n-(n:ℝ)=1 by unfold size; ring]
  apply le_trans (add_le_add_left e _)
  have z := size_pos n
  field_simp
  unfold size
  linarith

end FlagResolution.Design
