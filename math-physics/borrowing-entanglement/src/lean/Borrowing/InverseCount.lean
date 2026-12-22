module

public import Borrowing.PolynomialHeight

@[expose] public section

/-! The inverse exists at each integer rank, with no tie among the positive inputs. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {k n : ℕ} {L x y : ℝ}

theorem log_above_one {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    log a-log b ≤ |a-b| := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  have h := log_le_sub_one_of_pos (div_pos ha' hb')
  rw [log_div ha'.ne' hb'.ne',le_sub_iff_add_le,le_div_iff₀ hb'] at h
  apply le_of_mul_le_mul_right _ hb'
  linarith only [h,le_abs_self (a-b),mul_le_mul_of_nonneg_left hb (abs_nonneg (a-b))]

theorem log_census (k : ℕ) [NeZero k] (hx : 0 ≤ x) (hx' : x ≤ L) :
    log (census k L x) = x + 2*(k:ℝ)*log (height k L x) := by
  have hh := zero_lt_one.trans_le (height_base k hx hx')
  rw [census, log_mul (exp_pos _).ne' (by positivity),log_pow,log_exp]
  push_cast
  rfl

theorem log_count_change (k : ℕ) [NeZero k] (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ L) :
    (y-x)/2 ≤ log (census k L y)-log (census k L x) ∧
    log (census k L y)-log (census k L x) ≤ 3*(y-x)/2 := by
  have ha := height_base k hx (h.trans hy)
  have hb := height_base k (hx.trans h) hy
  have h1 := mul_le_mul_of_nonneg_left (log_above_one ha hb) (width_pos k).le
  have h2 := mul_le_mul_of_nonneg_left (log_above_one hb ha) (width_pos k).le
  rw [abs_sub_comm] at h2
  have h3 := height_change k hx h hy
  rw [log_census k (hx.trans h) hy,log_census k hx (h.trans hy)]
  unfold width at *
  constructor <;> linarith only [h1,h2,h3]

theorem count_stretch (k : ℕ) [NeZero k] (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ L) :
    (1+(y-x)/2)*census k L x ≤ census k L y := by
  have h1 := census_positive k hx (h.trans hy)
  have h2 := census_positive k (hx.trans h) hy
  have he := exp_le_exp.mpr (log_count_change k hx h hy).1
  rw [exp_sub,exp_log h1,exp_log h2,le_div_iff₀ h1] at he
  rw [add_comm]
  exact (mul_le_mul_of_nonneg_right (add_one_le_exp _) h1.le).trans he

theorem census_strict (k : ℕ) [NeZero k] (L : ℝ) :
    StrictMonoOn (census k L) (Set.Icc 0 L) := by
  intro x hx y hy h
  have hv : 1 < 1+(y-x)/2 := by linarith
  have hp := census_positive k hx.1 hx.2
  exact (lt_mul_of_one_lt_left hp hv).trans_le (count_stretch k hx.1 h.le hy.2)

theorem inverse_exists (k : ℕ) (i : Fin n) :
    ∃ x ∈ Set.Icc 0 (log n), census k (log n) x = slot i := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hc : Continuous (census k (log n)) := by unfold census height; fun_prop
  apply intermediate_value_Icc (log_natCast_nonneg n) hc.continuousOn
  rw [(census_ends k (log n)).1,(census_ends k (log n)).2,exp_log hn]
  exact ⟨slot_one i,slot_end i⟩

def massLog (k : ℕ) (i : Fin n) := Classical.choose (inverse_exists k i)

theorem mass_log_range (k : ℕ) (i : Fin n) : massLog k i ∈ Set.Icc 0 (log n) :=
  (Classical.choose_spec (inverse_exists k i)).1

theorem mass_count (k : ℕ) (i : Fin n) : census k (log n) (massLog k i) = slot i :=
  (Classical.choose_spec (inverse_exists k i)).2

theorem locate_mass (k : ℕ) [NeZero k] (i : Fin n) (hx : 0 ≤ x) (hx' : x ≤ log n) :
    massLog k i ≤ x ↔ slot i ≤ census k (log n) x := by
  rw [← mass_count k i]
  exact ((census_strict k (log n)).le_iff_le (mass_log_range k i) ⟨hx,hx'⟩).symm

theorem mass_location (k : ℕ) [NeZero k] (i : Fin n) :
    2*log (slot i)/3 ≤ massLog k i ∧ massLog k i ≤ log (slot i) := by
  obtain ⟨h,h'⟩ := mass_log_range k i
  have he := (log_count_change k le_rfl h h').2
  rw [(census_ends k (log n)).1,mass_count,log_one] at he
  refine ⟨by linarith,?_⟩
  rw [← mass_count k i,log_census k h h']
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (log_nonneg (height_base k h h')))

end Borrowing
