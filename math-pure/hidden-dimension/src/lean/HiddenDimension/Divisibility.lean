module

public import HiddenDimension.Feasibility

@[expose] public section

namespace FullTable
open Finset LastCut

variable {n d a : ℕ} {t : Sheet}

def RationalOn (n : ℕ) (t : Sheet) : Prop :=
  ∀ i j : Level n, ∃ q : ℚ, (q:ℝ) = t i j

theorem clear_multiple (h : Clears n a t) (v : a ∣ d) : Clears n d t := by
  obtain ⟨r,rfl⟩ := v
  intro i j p s
  obtain ⟨z,e⟩ := h i j p s
  exact ⟨r*z,by push_cast; rw [e]; ring⟩

theorem rational_clears (q : RationalOn n t) : ∃ d, 0 < d ∧ Clears n d t := by
  choose r e using q
  let f := fun p : Level n × Level n => (r p.1 p.2).den
  let a := ∏ p, f p
  refine ⟨a,prod_pos (fun p _ => Rat.den_pos _),?_⟩
  intro i j hi hj
  let u : Level n := ⟨i,Nat.lt_succ_of_le hi⟩
  let v : Level n := ⟨j,Nat.lt_succ_of_le hj⟩
  have dv : (r u v).den ∣ a := dvd_prod_of_mem f (mem_univ (u,v))
  obtain ⟨k,g⟩ := dv
  refine ⟨(k:ℤ)*(r u v).num,?_⟩
  change _ = (a:ℝ) * t u v
  rw [← e,g,Rat.cast_def]
  push_cast
  rw [mul_comm _ (k:ℝ),mul_assoc,mul_div_cancel₀]
  exact_mod_cast (r u v).den_pos.ne'

def Denominator (n a : ℕ) (t : Sheet) : Prop :=
  0 < a ∧ Clears n a t ∧ ∀ d, 0 < d → Clears n d t → a ≤ d

theorem denominator_exists (q : RationalOn n t) : ∃ a, Denominator n a t := by
  classical
  have h := rational_clears q
  exact ⟨Nat.find h,(Nat.find_spec h).1,(Nat.find_spec h).2,
    fun _ hd c => Nat.find_min' h ⟨hd,c⟩⟩

theorem divisor (h : Denominator n a t) : Clears n d t ↔ a ∣ d := by
  refine ⟨?_,clear_multiple h.2.1⟩
  intro u
  apply Nat.dvd_of_mod_eq_zero
  by_contra z
  have c : Clears n (d % a) t := by
    intro i j hi hj
    obtain ⟨x,g⟩ := u i j hi hj
    obtain ⟨y,b⟩ := h.2.1 i j hi hj
    have e : ((d % a : ℕ):ℝ) + (a:ℝ) * ((d / a : ℕ):ℝ) = d := by
      exact_mod_cast Nat.mod_add_div d a
    refine ⟨x - (d/a:ℕ) * y,?_⟩
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,g,b,show (d:ℝ) = _ from e.symm]
    ring
  exact (Nat.mod_lt d h.1).not_ge (h.2.2 _ (Nat.pos_of_ne_zero z) c)

theorem exact_dimensions (K : Type) [Field K] (f : Feasible n t) (q : RationalOn n t) :
    ∃ a, Denominator n a t ∧ ∀ d, 0 < d → (OneSpace K n d t ↔ a ∣ d) := by
  obtain ⟨a,h⟩ := denominator_exists q
  exact ⟨a,h,fun _ hd => (dimension_criterion K f hd).trans (divisor h)⟩

end FullTable
