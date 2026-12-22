module

public import CubicLifts.Orbit
public import CubicLifts.Witnesses041
public import CubicLifts.Witnesses067
public import CubicLifts.Witnesses097
public import CubicLifts.Witnesses127
public import CubicLifts.Witnesses157
public import CubicLifts.Witnesses191
public import CubicLifts.Witnesses227
public import CubicLifts.Witnesses257
public import CubicLifts.Witnesses283
public import CubicLifts.Witnesses331
public import CubicLifts.Witnesses367
public import CubicLifts.Witnesses401
public import CubicLifts.Witnesses439
public import CubicLifts.Witnesses467

/-! A small sieve links the table theorems to every prime of the interval. -/

@[expose] public section
namespace CubicLifts.Raw

def screen (p : ℕ) : Bool := [2,3,5,7,11,13,17,19].all fun d => decide (¬d ∣ p)

def interval := (List.range' 41 459).filter screen

theorem in_interval {p : ℕ} [Fact p.Prime] (h₁ : 41 ≤ p) (h₂ : p < 500) :
    p ∈ interval := by
  rw [interval,List.mem_filter,List.mem_range',screen,List.all_eq_true]
  refine ⟨⟨p-41,by omega,by omega⟩,?_⟩
  intro d hd
  rw [decide_eq_true_iff]
  intro h
  have e := (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd d h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  omega

set_option maxRecDepth 8192 in
theorem interval_list : interval = [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem range_covered : ∀ p ∈ interval, covered p := by
  rw [interval_list]
  simp only [List.forall_mem_cons]
  exact ⟨field_41,field_43,field_47,field_53,field_59,field_61,
    field_67,field_71,field_73,field_79,field_83,field_89,
    field_97,field_101,field_103,field_107,field_109,field_113,
    field_127,field_131,field_137,field_139,field_149,field_151,
    field_157,field_163,field_167,field_173,field_179,field_181,
    field_191,field_193,field_197,field_199,field_211,field_223,
    field_227,field_229,field_233,field_239,field_241,field_251,
    field_257,field_263,field_269,field_271,field_277,field_281,
    field_283,field_293,field_307,field_311,field_313,field_317,
    field_331,field_337,field_347,field_349,field_353,field_359,
    field_367,field_373,field_379,field_383,field_389,field_397,
    field_401,field_409,field_419,field_421,field_431,field_433,
    field_439,field_443,field_449,field_457,field_461,field_463,
    field_467,field_479,field_487,field_491,field_499, List.forall_mem_nil _⟩

theorem finite_density {p : ℕ} [Fact p.Prime] (h₁ : 41 ≤ p) (h₂ : p < 500)
    {c : ZMod p × ZMod p} (hs : smooth c) : 2*p ≤ 43*(useful c).card :=
  covered_density (by omega) (range_covered _ (in_interval h₁ h₂)) hs

end CubicLifts.Raw
