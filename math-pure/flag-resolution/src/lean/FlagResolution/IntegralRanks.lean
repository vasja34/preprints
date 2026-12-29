module

public import FlagResolution.Reports

/-! # Integer rank units and the intersection inequalities -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Module

/-- Integer units are local to the draw. -/
def UnitsOf (w : Draw) (x : ℝ) : Prop := ∃ n : ℤ, x = (n:ℝ)/w.dim

namespace UnitsOf
variable {w : Draw} {x y : ℝ}

theorem zero (w : Draw) : UnitsOf w 0 := ⟨0,by simp⟩

theorem one (w : Draw) : UnitsOf w 1 :=
  ⟨w.dim,by rw [Int.cast_natCast,div_self w.dim_pos.ne']⟩

theorem read (w : Draw) (i : Query) : UnitsOf w (w.read i) := ⟨w.count i,rfl⟩

theorem add (x' : UnitsOf w x) (y' : UnitsOf w y) : UnitsOf w (x+y) := by
  obtain ⟨i,rfl⟩ := x'
  obtain ⟨j,rfl⟩ := y'
  exact ⟨i+j, by rw [Int.cast_add,add_div]⟩

theorem sub (x' : UnitsOf w x) (y' : UnitsOf w y) : UnitsOf w (x-y) := by
  obtain ⟨i,rfl⟩ := x'
  obtain ⟨j,rfl⟩ := y'
  exact ⟨i-j, by rw [Int.cast_sub,sub_div]⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, UnitsOf w (f i)) : UnitsOf w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem positive (h : UnitsOf w x) (hx : 0 < x) : 1/(w.dim:ℝ) ≤ x := by
  obtain ⟨n,rfl⟩ := h
  have hn : (0:ℝ) < n := (div_pos_iff_of_pos_right w.dim_pos).mp hx
  have hz : (1:ℤ) ≤ n := by
    have := (Int.cast_pos (R := ℝ)).mp hn
    omega
  exact div_le_div_of_nonneg_right (by exact_mod_cast hz) w.dim_pos.le

theorem detect {N : ℕ} (h : UnitsOf w x) (u : (N:ℝ)*x ≤ 1) :
    (N:ℝ)*x ≤ if N ≤ w.dim then 1 else 0 := by
  split
  · exact u
  · rename_i small
    by_contra! v
    have hx : 0 < x := pos_of_mul_pos_right v (Nat.cast_nonneg N)
    have l := (mul_le_mul_of_nonneg_left (h.positive hx) (Nat.cast_nonneg N)).trans u
    rw [← mul_div_assoc,mul_one,div_le_one w.dim_pos] at l
    exact small (by exact_mod_cast l)

end UnitsOf

namespace Draw
variable (w : Draw)

theorem meet_bound (s t : Submodule w.K w.V) :
    (finrank w.K s:ℝ)/w.dim + (finrank w.K t:ℝ)/w.dim - 1 ≤
      (finrank w.K (s ⊓ t : Submodule w.K w.V):ℝ)/w.dim := by
  have h := s.finrank_sup_add_finrank_inf_eq t
  have h' : finrank w.K s + finrank w.K t ≤
      w.dim + finrank w.K (s ⊓ t : Submodule w.K w.V) := by
    rw [← h]
    exact Nat.add_le_add_right (s ⊔ t : Submodule w.K w.V).finrank_le _
  rw [← add_div,sub_le_iff_le_add,← div_self w.dim_pos.ne',← add_div,
    div_le_div_iff_of_pos_right w.dim_pos,add_comm _ (w.dim:ℝ)]
  exact_mod_cast h'

theorem ab (a b : ℝ) : w.read (.A a) + w.read (.B b) - 1 ≤ w.read (.AB a b) := by
  simp only [read,count,Int.cast_natCast]
  exact w.meet_bound (w.A.atCut a) (w.B.atCut b)

theorem ca (c a : ℝ) : w.read (.C c) + w.read (.A a) - 1 ≤ w.read (.CA c a) := by
  simp only [read,count,Int.cast_natCast]
  exact w.meet_bound (w.C.atCut c) (w.A.atCut a)

theorem cb (c b : ℝ) : w.read (.C c) + w.read (.B b) - 1 ≤ w.read (.CB c b) := by
  simp only [read,count,Int.cast_natCast]
  exact w.meet_bound (w.C.atCut c) (w.B.atCut b)

theorem tri (c a b : ℝ) :
    w.read (.C c) + w.read (.A a) + w.read (.B b) - 2 ≤ w.read (.T c a b) := by
  have z : w.read (.C c) + w.read (.AB a b) - 1 ≤ w.read (.T c a b) := by
    simp only [read,count,Int.cast_natCast]
    exact w.meet_bound (w.C.atCut c) (w.A.atCut a ⊓ w.B.atCut b)
  linarith [w.ab a b]

end Draw
end FlagResolution
