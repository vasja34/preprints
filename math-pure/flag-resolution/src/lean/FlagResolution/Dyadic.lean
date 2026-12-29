module

public import FlagResolution.Tail
public import FlagResolution.Discretize

/-! # Choosing a finite set that supports a repeated doubling test -/

@[expose] public section
noncomputable section
namespace FlagResolution.Chains
open Finset Cells

def doubles (n : ℕ) : Steps := (range n).image fun i => (2^i,2^i)
def levels (n : ℕ) := (range n).image fun i => level 1 (2^n) (2^i)

theorem doubles_plan (n : ℕ) : Plan (doubles n) (2^n) := by
  induction n with
  | zero => simpa [doubles] using first
  | succ k ih =>
    have t := extend ih ih.goal
    simpa [doubles,range_add_one,image_insert,pow_succ,mul_two] using t

theorem exp_lt {i j : ℕ} (h : i < j) : (2:ℕ)^i < 2^j :=
  pow_lt_pow_right₀ (by decide) h

theorem distinct (n : ℕ) : (levels n).card = n ∧ (doubles n).card = n := by
  constructor
  · rw [levels,card_image_of_injective,card_range]
    intro i j h
    simp only [level,mul_one,sub_right_inj,Nat.cast_inj] at h
    exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective h
  · rw [doubles,card_image_of_injective,card_range]
    intro i j h
    exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective (congrArg Prod.fst h)

theorem positive_levels (n : ℕ) : ∀ a ∈ levels n, 0 < a := by
  intro a h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rw [level,mul_one,sub_pos,Nat.cast_lt]
  exact exp_lt (mem_range.mp hi)

theorem from_level {n i : ℕ} (h : i ≤ n) :
    level 1 (2^n) (2^i) ∈ cuts (levels n) := by
  rcases h.eq_or_lt with rfl|l
  · exact Or.inl (by simp [level])
  have e : level 1 (2^n) (2^i) ∈ levels n := mem_image.mpr ⟨i,mem_range.mpr l,rfl⟩
  exact Or.inr (by rw [abs_of_pos (positive_levels n _ e)]; exact e)

theorem by_doubling (n : ℕ) {q : Query} (h : q ∈ tests 1 (2^n) (doubles n)) :
    q.onSet (cuts (levels n)) := by
  have z : (0:ℝ) ∈ cuts (levels n) := Or.inl rfl
  simp only [tests,baseTests,Set.mem_insert_iff,Set.mem_singleton_iff,
    Set.mem_union,Set.mem_iUnion] at h
  rcases h with rfl | (rfl | rfl | rfl | rfl | rfl) | ⟨j,d,hj⟩
  · exact (by simpa using from_level (Nat.zero_le n) : level 1 (2^n) 1 ∈ cuts (levels n))
  · exact ⟨z,z⟩
  · exact z
  · exact z
  · exact ⟨z,z⟩
  · exact ⟨z,z⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp d
  have a := mem_range.mp hi
  have t := from_level a.le
  have u : -level 1 (2^n) (2^i) ∈ cuts (levels n) := by
    simp only [cuts,Set.mem_ofPred_eq,neg_eq_zero,abs_neg] at t ⊢
    exact t
  have c := from_level (show i+1 ≤ n from a)
  rw [pow_succ,mul_two] at c
  simp only [step,stepTests,Set.mem_insert_iff,Set.mem_singleton_iff] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨c,u,u⟩
  · exact c
  · exact u
  · exact u
  · exact ⟨t,u⟩
  · exact ⟨t,u⟩

end FlagResolution.Chains
