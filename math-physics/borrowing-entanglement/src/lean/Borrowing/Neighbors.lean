module

public import Borrowing.Split

@[expose] public section

/-! Swap neighboring copies in a geometric catalyst. Keep the two end labels. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n : ℕ} {d : ℝ}

def neighbor (l : Fin n × Fin 2) : Fin n × Fin 2 :=
  if l.2 = 0 then
    if l.1.val = 0 then l else (⟨l.1.val-1,by omega⟩,1)
  else
    if h : l.1.val+1 < n then (⟨l.1.val+1,h⟩,0) else l

theorem neighbor_twice (l : Fin n × Fin 2) : neighbor (neighbor l) = l := by
  rcases l with ⟨i,j⟩
  fin_cases j
  · by_cases h : i.val = 0
    · simp [neighbor,h]
    have ht : i.val-1+1 = i.val := by omega
    simp [neighbor,h,ht]
  · by_cases h : i.val+1 < n <;> simp [neighbor,h]

def adjacent (n : ℕ) : Equiv.Perm (Fin n × Fin 2) :=
  ⟨neighbor,neighbor,neighbor_twice,neighbor_twice⟩

def upperRatio (d : ℝ) := √(1+2*d)
def lowerRatio (d : ℝ) := √(1-2*d)

theorem upper_spec (hd : 0 ≤ d) :
    1 ≤ upperRatio d ∧ upperRatio d ≤ 1+d ∧ upperRatio d^2 = 1+2*d := by
  have ht : upperRatio d^2 = 1+2*d := sq_sqrt (by positivity)
  have hp : 0 ≤ upperRatio d := sqrt_nonneg _
  exact ⟨by nlinarith,by nlinarith,ht⟩

theorem lower_spec (hd : 0 ≤ d) (h : d ≤ 1/2) :
    0 ≤ lowerRatio d ∧ lowerRatio d ≤ 1 ∧ 1-2*d ≤ lowerRatio d ∧ lowerRatio d^2 = 1-2*d := by
  have ht : lowerRatio d^2 = 1-2*d := sq_sqrt (by linarith)
  have hp : 0 ≤ lowerRatio d := sqrt_nonneg _
  have hu : lowerRatio d ≤ 1 := by nlinarith
  exact ⟨hp,hu,by nlinarith,ht⟩

theorem joint_spec (hd : 0 ≤ d) (h : d ≤ 1/2) :
    (upperRatio d * lowerRatio d-1)^2 ≤ 16*d^4 := by
  obtain ⟨ha,_,he⟩ := upper_spec hd
  obtain ⟨hb,_,_,hf⟩ := lower_spec hd h
  have hp := mul_nonneg (zero_le_one.trans ha) hb
  have ht : (upperRatio d*lowerRatio d)^2 = 1-4*d^2 := by rw [mul_pow,he,hf]; ring
  have hu : upperRatio d*lowerRatio d ≤ 1 := by nlinarith
  have hl : 1-4*d^2 ≤ upperRatio d*lowerRatio d := by nlinarith
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hu)
    (show 1-upperRatio d*lowerRatio d ≤ 4*d^2 by linarith) 2]

theorem binary_roots (hd : 0 ≤ d) (h : d ≤ 1/2) :
    √(splitPair d hd h 0) = √(1/2)*upperRatio d ∧
    √(splitPair d hd h 1) = √(1/2)*lowerRatio d := by
  change √(1/2+d) = _ ∧ √(1/2-d) = _
  unfold upperRatio lowerRatio
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2),← sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  constructor <;> congr 1 <;> ring

end Borrowing
