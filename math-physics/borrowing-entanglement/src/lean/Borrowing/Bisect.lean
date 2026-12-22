module

public import Borrowing.PolynomialList

@[expose] public section

/-! A fixed evaluation budget for real bisection of the log count. -/
noncomputable section
namespace Borrowing
open Real
variable {n k : ℕ} {η : ℝ}

def halfWidth (n t : ℕ) := log n / (2:ℝ)^(t+1)

def advanceLower (k : ℕ) (i : Fin n) (t : ℕ) (a : ℝ) :=
  let x := a + halfWidth n t
  if x+2*(k:ℝ)*log (height k (log n) x) < log (slot i) then x else a

def lowerPoint (k : ℕ) (i : Fin n) : ℕ → ℝ
  | 0 => 0
  | t+1 => advanceLower k i t (lowerPoint k i t)

theorem count_decision (k : ℕ) [NeZero k] (i : Fin n) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ log n) :
    x+2*(k:ℝ)*log (height k (log n) x) < log (slot i) ↔ x < massLog k i := by
  rw [← log_census k hx h,← not_le,← not_le (a:=massLog k i),locate_mass k i hx h,
    log_le_log_iff (zero_lt_one.trans_le (slot_one i)) (census_positive _ hx h)]

theorem bisection_bracket (k : ℕ) [NeZero k] (i : Fin n) (t : ℕ) :
    0 ≤ lowerPoint k i t ∧ lowerPoint k i t ≤ massLog k i ∧
    massLog k i ≤ lowerPoint k i t + log n/2^t ∧
    lowerPoint k i t + log n/2^t ≤ log n := by
  induction t with
  | zero => simpa only [lowerPoint,le_refl,pow_zero,div_one,zero_add,true_and,and_true,
      Set.mem_Icc] using mass_log_range k i
  | succ t ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih
    have he : 2*halfWidth n t = log n/2^t := by unfold halfWidth; rw [pow_succ]; ring
    have ht : 0 ≤ halfWidth n t := div_nonneg (log_natCast_nonneg _) (by positivity)
    rw [lowerPoint,advanceLower]
    dsimp only
    simp only [count_decision k i (x:=lowerPoint k i t + halfWidth n t)
      (by linarith) (by linarith)]
    split <;> unfold halfWidth at * <;> constructor
    all_goals repeat' first | apply And.intro | linarith

def bisectSteps (n : ℕ) (η : ℝ) := ⌈log (log n/η)/log 2⌉₊

theorem enough_steps (n : ℕ) (hη : 0 < η) :
    log n/2^(bisectSteps n η) ≤ η := by
  rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ hη]
  rcases (log_natCast_nonneg n).eq_or_lt with h|h
  · rw [← h,zero_div]
    positivity
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have he := Nat.le_ceil (log (log n/η)/log 2)
  rw [div_le_iff₀ h2,log_le_iff_le_exp (by positivity),exp_natCast_mul,
    exp_log (by norm_num : (0:ℝ) < 2)] at he
  exact he

theorem steps_bound (n : ℕ) (η : ℝ) :
    (bisectSteps n η:ℝ) < 1 + max 0 (log (log n/η)/log 2) := by
  rw [add_comm]
  refine lt_of_le_of_lt ?_ (Nat.ceil_lt_add_one (le_max_left _ _))
  exact Nat.cast_le.mpr (Nat.ceil_mono (le_max_right _ _))

def logApprox (k : ℕ) (η : ℝ) (i : Fin n) :=
  if i.val = 0 then 0
  else if i.val+1 = n then log n
  else lowerPoint k i (bisectSteps n η) + halfWidth n (bisectSteps n η)

theorem ends_exact (k : ℕ) [NeZero k] (i : Fin n) :
    (i.val = 0 → massLog k i = 0) ∧ (i.val+1 = n → massLog k i = log n) := by
  have hs := (census_strict k (log n)).injOn
  have ht := log_natCast_nonneg n
  constructor
  · intro h
    apply hs (mass_log_range _ _) ⟨le_rfl,ht⟩
    rw [mass_count,(census_ends k (log n)).1]
    simp [slot,h]
  intro h
  have hn : (0:ℝ) < n := by exact_mod_cast ((Nat.zero_le _).trans_lt i.isLt)
  apply hs (mass_log_range _ _) ⟨ht,le_rfl⟩
  rw [mass_count,(census_ends k (log n)).2,exp_log hn,slot]
  exact_mod_cast h

theorem log_approximation (k : ℕ) [NeZero k] (hη : 0 < η) (i : Fin n) :
    |logApprox k η i-massLog k i| ≤ η/2 := by
  rw [logApprox]
  split
  · rename_i h; rw [(ends_exact k i).1 h,sub_self,abs_zero]; positivity
  split
  · rename_i h; rw [(ends_exact k i).2 h,sub_self,abs_zero]; positivity
  obtain ⟨_,ha,hb,_⟩ := bisection_bracket k i (bisectSteps n η)
  have he : halfWidth n (bisectSteps n η) = log n/2^(bisectSteps n η)/2 := by
    rw [halfWidth,pow_succ]; ring
  rw [he,abs_le]
  constructor <;> linarith only [ha,hb,enough_steps n hη]

end Borrowing
