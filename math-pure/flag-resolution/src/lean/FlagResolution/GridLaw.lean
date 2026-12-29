module

public import FlagResolution.Atoms
public import FlagResolution.Mix

/-! # Exact agreement at all combinations of cuts on one lattice -/

@[expose] public section
noncomputable section
namespace FlagResolution

theorem grid_add {h a b : ℝ} (ha : a ∈ grid h) (hb : b ∈ grid h) : a+b ∈ grid h := by
  obtain ⟨z,rfl⟩ := ha
  obtain ⟨w,rfl⟩ := hb
  exact ⟨z+w,by simp [add_mul]⟩

namespace Grid.Profile
variable {h : ℝ} {q : ℝ → ℝ} (p : Profile q h)

def mass : Mix.Mass ℕ := ⟨weight q h,p.weight_nonneg,p.total⟩

def law (K : Type) [Field K] := Mix.law p.mass (atom K h)

include p
theorem sum_pair {a b : ℝ} (x : a ∈ grid h) (y : b ∈ grid h) :
    HasSum (fun n => weight q h n * pair (ramp (radius h n)) a b) (pair q a b) := by
  by_cases z : a+b < 0
  · simpa only [pair,z,ite_true,mul_sub,mul_add,mul_one] using
      ((p.grid_sum x).add (p.grid_sum y)).sub p.total
  · simp [pair,z]

theorem sum_triple {c a b : ℝ} (x : c ∈ grid h) (y : a ∈ grid h) (z : b ∈ grid h) :
    HasSum (fun n => weight q h n * flat (ramp (radius h n)) (.T c a b)) (flat q (.T c a b)) := by
  by_cases v : inside c a b
  · have l := p.grid_sum (grid_neg (grid_add (grid_add x y) z))
    have r := ((((p.grid_sum x).add (p.grid_sum y)).add (p.grid_sum z)).sub
      (p.total.mul_right 2)).add l
    simpa only [flat,v,ite_true,mul_add,mul_sub,one_mul] using r
  · simp [flat,v]

theorem sum_query {i : Query} (e : i.onSet (grid h)) :
    HasSum (fun n => weight q h n * flat (ramp (radius h n)) i) (flat q i) := by
  cases i with
  | A a | B a | C a => exact p.grid_sum e
  | AB a b | CA a b | CB a b => exact p.sum_pair e.1 e.2
  | T c a b => exact p.sum_triple e.1 e.2.1 e.2.2

variable (K : Type) [Field K]

theorem exact_law : (p.law K).matchesOn (flat q) (grid h) := by
  intro i hi
  apply Mix.mean
  simp_rw [fun k => atom_read K p.pos k hi]
  exact p.sum_query hi

theorem inverse : (p.law K).invDim = q 0 - q h := by
  apply Mix.inverse
  simp_rw [atom_dim]
  simpa only [drop,radius,Nat.cast_zero,zero_mul,zero_add,one_mul] using! p.reciprocal

theorem tail (k : ℕ) : (p.law K).tail (2*(k+1)) =
    2*((k:ℝ)+1)*q (k*h) - 2*k*q (radius h k) := by
  apply Mix.tail
  rw [← hasSum_nat_add_iff' k]
  have z : (∑ i ∈ Finset.range k,
      if 2*(k+1) ≤ (atom K h i).dim then p.mass.value i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [atom_dim,ite_eq_right (by have := Finset.mem_range.mp hi; omega)]
  rw [z,sub_zero]
  simp_rw [atom_dim,fun i => ite_eq_left (by omega : 2*(k+1) ≤ 2*(i+k+1))
    (t := p.mass.value (i+k)) (e := 0)]
  rw [show 2*((k:ℝ)+1)*q (k*h) - 2*k*q (radius h k) = 2 * rest q h 0 k by
    simp [rest,drop]; ring]
  exact p.tail_total k

end Grid.Profile
end FlagResolution
