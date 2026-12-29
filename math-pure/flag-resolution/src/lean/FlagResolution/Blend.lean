module

public import FlagResolution.Seven

/-! # Matching the prescribed Gaussian means on the seven rows -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window

theorem moments (h v : ℝ) :
    (∑ j, weight h v j * (row j).rise) = (ideal h).rise ∧
    (∑ j, weight h v j * (row j).allLow) = (ideal h).allLow ∧
    (∑ j, weight h v j * (row j).ma) = (ideal h).ma ∧
    (∑ j, weight h v j * (row j).mb) = (ideal h).mb ∧
    (∑ j, weight h v j * (row j).mc) = (ideal h).mc := by
  simp only [Fin.sum_univ_seven]
  norm_num [weight,row,regular,exceptional,Data.turn,ideal,max_def]
  constructor
  · ring
  constructor
  · ring
  ring

theorem axis_average (h v : ℝ) (i : Sign) :
    ∑ j, weight h v j * axis (row j).rise i = axis (ideal h).rise i := by
  have t := (moments h v).1
  have a : (∑ j, weight h v j * (1/2)) = 1/2 := by rw [← Finset.sum_mul,weight_sum,one_mul]
  cases i <;> simp only [axis,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,a,t]

theorem both_average (h v : ℝ) (i k : Sign) :
    ∑ j, weight h v j * both (row j).rise i k = both (ideal h).rise i k := by
  have t := (moments h v).1
  cases i <;> cases k <;> simp only [both,mul_zero,Finset.sum_const_zero,t,
    mul_left_comm (weight h v _) 2,← Finset.mul_sum]

theorem three_average (h v : ℝ) (i k l : Sign) :
    ∑ j, weight h v j * (row j).three i k l = (ideal h).three i k l := by
  obtain ⟨_,t,a,b,c⟩ := moments h v
  cases i <;> cases k <;> cases l <;>
    simp only [Data.three,mul_zero,Finset.sum_const_zero,a,b,c,t]

theorem blend (h v : ℝ) {d : Fin 7 → Draw} (e : ∀ j, Displays h (d j).read (row j)) :
    Displays h (fun i => ∑ j, weight h v j*(d j).read i) (ideal h) := by
  constructor
  · intro i
    simp_rw [fun j => (e j).A i,axis_average]
  · intro i
    simp_rw [fun j => (e j).B i,axis_average]
  · intro i
    simp_rw [fun j => (e j).C i,axis_average]
  · intro i k
    simp_rw [fun j => (e j).AB i k,both_average]
  · intro i k
    simp_rw [fun j => (e j).CA i k,both_average]
  · intro i k
    simp_rw [fun j => (e j).CB i k,both_average]
  intro i k l
  simp_rw [fun j => (e j).T i k l,three_average]

end FlagResolution.Window
