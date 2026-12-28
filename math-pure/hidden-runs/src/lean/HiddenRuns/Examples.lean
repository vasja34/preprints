module

public import HiddenRuns.Limit
public import HiddenRuns.Calendar

@[expose] public section
noncomputable section
namespace HiddenRuns


namespace Reader

def word := inputBits 3
def volume := bits 3
def longD := longPriceD 3
def longT := longPriceT 3

theorem word_size : Reader.word = 13 := by norm_num [word,inputBits,priv]
theorem total_size : Reader.volume = 24 := by norm_num [volume,bits]
theorem run_flat : Reader.longD = 12 / 23 := by norm_num [longD,longPriceD,bits,overlap]
theorem run_circuit : Reader.longT = 48 / 95 := by norm_num [longT,longPriceT,bits,overlap,edge]

def flatForm (x y z : ℝ) := x^2+y^2+z^2+5/12*x*(y+z)+1/12*y*z

def lightForm (x y z : ℝ) := flatForm x y z + ((x+y+z)^2/2-x^2-y^2-z^2)/24

def unbalanced (x y z : ℝ) := max 0 (max (x-y-z) (max (y-x-z) (z-x-y)))

def circuitForm (x y z : ℝ) := lightForm x y z + (unbalanced x y z)^2/48

def dual (g : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) := 2*(x+y+z)-g x y z
def flat := dual flatForm (36/55) (228/275) (228/275)
def circuit := dual circuitForm (336/527) (432/527) (432/527)

theorem flat_price : Reader.flat = 636 / 275 := by norm_num [flat,dual,flatForm]
theorem circuit_price : Reader.circuit = 1200 / 527 := by
  norm_num [circuit,dual,circuitForm,unbalanced,lightForm,flatForm,max_def]

theorem heavy_formula (x y z : ℝ) (h : y+z ≤ x) (p : 0 ≤ y) (q : 0 ≤ z) :
    circuitForm x y z = flatForm x y z + (2*y*z)/24 := by
  have w : unbalanced x y z = x-y-z := by
    unfold unbalanced
    have z0 : max (y-x-z) (z-x-y) ≤ x-y-z := max_le (by linarith) (by linarith)
    rw [max_eq_left z0,max_eq_right (by linarith)]
  unfold circuitForm lightForm
  rw [w]
  ring

theorem flat_nonneg (x y z : ℝ) : 0 ≤ flatForm x y z := by
  unfold flatForm
  linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg (x+y), sq_nonneg (x+z), sq_nonneg (y+z)]

theorem light_nonneg (x y z : ℝ) : 0 ≤ lightForm x y z := by
  unfold lightForm flatForm
  linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg (x+y), sq_nonneg (x+z), sq_nonneg (y+z)]

theorem flat_global (x y z : ℝ) : dual flatForm x y z ≤ flat := by
  have e : flat - dual flatForm x y z = flatForm (x-36/55) (y-228/275) (z-228/275) := by
    rw [flat_price]
    unfold dual flatForm
    ring
  rw [← sub_nonneg,e]
  exact flat_nonneg _ _ _

theorem circuit_global (x y z : ℝ) : dual circuitForm x y z ≤ circuit := by
  have e : circuit - dual circuitForm x y z =
      lightForm (x-336/527) (y-432/527) (z-432/527)+(unbalanced x y z)^2/48 := by
    rw [circuit_price]
    unfold dual circuitForm lightForm flatForm
    ring
  rw [← sub_nonneg,e]
  exact add_nonneg (light_nonneg _ _ _) (by positivity)

theorem date_difference : flat - circuit = 5172 / 144925 ∧ circuit < flat := by
  norm_num [flat_price,circuit_price]

def pattern : Finset ℤ := {0,1,3}

theorem fail : stamps pattern {0,1,2} = ∅ := by decide
theorem first : stamps pattern {0,1,3} = {0} := by decide
theorem altered : stamps pattern {0,1,3,4} = {0} := by decide
theorem overlapping : stamps pattern {0,1,2,3,4} = {0,1} := by decide

end Reader
end HiddenRuns
