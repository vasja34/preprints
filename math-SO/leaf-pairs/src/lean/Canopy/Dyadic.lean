import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace Canopy
open Finset
abbrev Names := Finset ℕ
abbrev Profile := ℕ → ℕ
abbrev Reading := ℕ → ℕ → ℕ
def mass (f : Profile) (s : Names) := ∑ i ∈ s, 2 ^ f i


variable {f : Profile} {s a b : Names} {k m i : ℕ}

theorem atom_le (hi : i ∈ s) : 2 ^ f i ≤ mass f s :=
  single_le_sum (f := fun i => (2:ℕ)^f i) (fun _ _ => Nat.zero_le _) hi

theorem positive (h : s.Nonempty) : 0 < mass f s := by
  obtain ⟨i, hi⟩ := h
  exact lt_of_lt_of_le (by exact Nat.two_pow_pos _) (atom_le hi)

theorem nonempty (h : 0 < mass f s) : s.Nonempty := by
  by_contra! he
  simp [mass, he] at h

theorem add_mass (f : Profile) (h : Disjoint a b) :
    mass f (a ∪ b) = mass f a + mass f b := sum_union h

theorem tail_mass (f : Profile) (h : a ⊆ s) :
    mass f (s \ a) + mass f a = mass f s := sum_sdiff h

theorem units (h : ∀ i ∈ s, k ≤ f i) : 2 ^ k ∣ mass f s := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i t hi ih =>
    simp only [mass, sum_insert hi]
    exact Nat.dvd_add (pow_dvd_pow 2 (h i (mem_insert_self ..)))
      (ih fun x hx => h x (mem_insert_of_mem hx))

theorem twice (k : ℕ) : 2^(k+1) = 2^k + 2^k := by rw [pow_succ, Nat.mul_two]

/-- Greedy exact fill. The remaining capacity stays divisible by each remaining item. -/
theorem fill (enough : m ≤ mass f s) (ok : ∀ i ∈ s, 2^f i ∣ m) :
    ∃ a ⊆ s, mass f a = m := by
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    by_cases hm : m = 0
    · exact ⟨∅, empty_subset _, by simp [mass, hm]⟩
    obtain ⟨i, hi, hi'⟩ := exists_max_image s f (nonempty (show 0 < mass f s by omega))
    have he : mass f (s.erase i) + 2^f i = mass f s :=
      sum_erase_add s (fun x => (2:ℕ)^f x) hi
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (ok i hi)
    obtain ⟨a, ha, heq⟩ := ih _ (erase_ssubset hi) (m := m - 2^f i) (by omega)
      (fun x hx => Nat.dvd_sub (ok x (mem_of_mem_erase hx))
          (pow_dvd_pow 2 (hi' x (mem_of_mem_erase hx))))
    refine ⟨insert i a, insert_subset hi (ha.trans (erase_subset ..)), ?_⟩
    have hn : i ∉ a := fun h => notMem_erase i s (ha h)
    unfold mass at *
    rw [sum_insert hn, heq]
    omega

theorem residue (div : 2^(k+1) ∣ mass f s) (h : ∃ i ∈ s, f i ≤ k) :
    2^(k+1) ≤ mass f (s.filter fun i => f i ≤ k) := by
  obtain ⟨i, hi, hle⟩ := h
  apply Nat.le_of_dvd (positive ⟨i, mem_filter.mpr ⟨hi, hle⟩⟩)
  have hd : 2^(k+1) ∣ mass f (s.filter fun i => ¬ f i ≤ k) :=
    units fun _ hx => Nat.lt_of_not_ge (mem_filter.mp hx).2
  apply (Nat.dvd_add_iff_left hd).mpr
  unfold mass
  rwa [sum_filter_add_sum_filter_not]

theorem repeat_min (hi : i ∈ s) (low : ∀ j ∈ s, f i ≤ f j)
    (div : 2^(f i+1) ∣ mass f s) : ∃ j ∈ s, j ≠ i ∧ f j = f i := by
  by_contra! no
  have hd : 2^(f i+1) ∣ mass f (s.erase i) := by
    apply units
    intro j hj
    obtain ⟨ne, inS⟩ := mem_erase.mp hj
    exact lt_of_le_of_ne (low j inS) (Ne.symm (no j inS ne))
  have u : 2^(f i+1) ∣ 2^f i := by
    apply (Nat.dvd_add_iff_right hd).mpr
    unfold mass
    rwa [sum_erase_add _ _ hi]
  have hh := Nat.le_of_dvd (Nat.two_pow_pos _) u
  rw [twice] at hh
  have := Nat.two_pow_pos (f i)
  omega

end Canopy
