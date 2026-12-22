module

public import Borrowing.InverseCount

@[expose] public section

/-! A family depending only on the order and rank budget. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {k m n : ℕ}

def level (x : ℝ) := exp (-x/2)
def entry (k : ℕ) (i : Fin n) := level (massLog k i)
def massEnergy (k n : ℕ) := ∑ i : Fin n, entry k i ^ 2

theorem level_positive (x : ℝ) : 0 < level x := exp_pos _

theorem level_sq (x : ℝ) : level x ^ 2 = exp (-x) := by
  rw [level,sq,← exp_add,show -x/2 + -x/2 = -x by ring]

theorem level_le {x y : ℝ} : level x ≤ level y ↔ y ≤ x := by
  rw [level,level,exp_le_exp]
  constructor <;> intro h <;> linarith

theorem level_le_one {x : ℝ} : level x ≤ 1 ↔ 0 ≤ x := by
  rw [level,exp_le_one_iff]
  constructor <;> intro h <;> linarith

theorem level_product (x : ℝ) {p : ℝ} (hp : 0 < p) :
    level x * √p = level (x + -log p) := by
  have he : √p = level (-log p) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (level_positive _).le).mp
    rw [sq_sqrt hp.le,level_sq,neg_neg,exp_log hp]
  rw [he,level,level,level,← exp_add]
  congr 1
  ring

theorem entry_sq (k : ℕ) (i : Fin n) :
    slot i * entry k i ^ 2 = height k (log n) (massLog k i) ^ (2*k) := by
  rw [entry,level_sq,← mass_count k i,census,exp_neg]
  have := exp_pos (massLog k i)
  field_simp

theorem mass_energy_positive (k n : ℕ) [NeZero n] : 0 < massEnergy k n :=
  sum_pos (fun i _ => pow_pos (level_positive (massLog k i)) _) univ_nonempty

def profile (k n : ℕ) [NeZero n] : Catalyst n :=
  ⟨fun i => entry k i / √(massEnergy k n),
    fun i => div_nonneg (level_positive _).le (sqrt_nonneg _), by
      simp only [div_pow,sq_sqrt (mass_energy_positive k n).le]
      simp only [div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ (mass_energy_positive k n).ne'⟩

theorem profile_value (k : ℕ) [NeZero n] (i : Fin n) :
    profile k n i = entry k i / √(massEnergy k n) := rfl

theorem profile_antitone (k : ℕ) [NeZero k] [NeZero n] : Antitone (profile k n) := by
  intro i j h
  rw [profile_value,profile_value]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  rw [entry,entry,level_le,locate_mass k i (mass_log_range k j).1 (mass_log_range k j).2,mass_count]
  unfold slot
  exact add_le_add_left (Nat.cast_le.mpr h) _

def heightsAt (k : ℕ) [NeZero n] (p : Spectrum m) (i : Fin (n*m)) :=
  √(massEnergy k n) * branch (profile k n) p i

theorem heights_ordered (k : ℕ) [NeZero n] (p : Spectrum m) :
    Antitone (heightsAt (n:=n) k p) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (branch_ordered _ _ h) (sqrt_nonneg _)

theorem heights_nonneg (k : ℕ) [NeZero n] (p : Spectrum m) (i : Fin (n*m)) :
    0 ≤ heightsAt k p i :=
  mul_nonneg (sqrt_nonneg _) (branch_nonneg _ _ _)

theorem heights_sum (k : ℕ) [NeZero n] (p : Spectrum m) (f : ℝ → ℝ) :
    ∑ l : Fin (n*m), f (heightsAt k p l) = ∑ i : Fin n, ∑ j, f (entry k i * √(p j)) := by
  unfold heightsAt
  rw [sum_branch (profile k n) p (fun z => f (√(massEnergy k n) * z))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he := sqrt_pos_of_pos (mass_energy_positive k n)
  rw [profile_value,← mul_assoc,mul_div_cancel₀ _ he.ne']

theorem heights_le_one (k : ℕ) [NeZero n] (p : Spectrum m) (i : Fin (n*m)) :
    heightsAt k p i ≤ 1 := by
  unfold heightsAt branch sorted
  simp only [Function.comp_apply,product,profile_value]
  have he := sqrt_pos_of_pos (mass_energy_positive k n)
  rw [← mul_assoc,mul_div_cancel₀ _ he.ne']
  exact (mul_le_of_le_one_left (sqrt_nonneg _) (level_le_one.mpr (mass_log_range k _).1)).trans
    (sqrt_le_one.mpr (p.le_one _))

end Borrowing
