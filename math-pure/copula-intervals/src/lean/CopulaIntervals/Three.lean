module

public import CopulaIntervals.Dilation

@[expose] public section
namespace Prefix

theorem integral_peak {n i j : ℕ} {a b : Grid ℤ} (h : Coherent n a b)
    (hi : i ≤ n) (hj : j ≤ n) (u : ℤ) :
    ∃ m : ℤ, (∃ f, RealCopula n f ∧ Within n a b f ∧ (u:ℝ)*f i j = m) ∧
      ∀ f, Within n a b f → (u:ℝ)*f i j ≤ m := by
  obtain ⟨⟨p,hp,bp,ep⟩,⟨q,hq,bq,eq⟩⟩ := h i j hi hj
  by_cases pos : 0 ≤ u
  · refine ⟨u*b i j,⟨q,hq,bq,by rw [eq,Int.cast_mul]⟩,?_⟩
    intro f hf
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_left (hf i j hi hj).2 (by exact_mod_cast pos)
  · refine ⟨u*a i j,⟨p,hp,bp,by rw [ep,Int.cast_mul]⟩,?_⟩
    intro f hf
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonpos_left (hf i j hi hj).1 (by exact_mod_cast le_of_not_ge pos)

theorem two_readings {n i j s t : ℕ} {a b : Grid ℤ} (h : Coherent n a b)
    (hi : i ≤ n) (hj : j ≤ n) (hs : s ≤ n) (ht : t ≤ n)
    (u v : ℤ) {c : ℝ}
    (fixed : ∀ f, RealCopula n f → Within n a b f → (u:ℝ)*f i j+(v:ℝ)*f s t = c) :
    ∃ m : ℤ, c = m := by
  obtain ⟨m,⟨p,hp,bp,ep⟩,upper⟩ := integral_peak h hi hj u
  obtain ⟨l,⟨q,hq,bq,eq⟩,lower⟩ := integral_peak h hs ht (-v)
  specialize upper q bq
  specialize lower p bp
  rw [Int.cast_neg] at eq lower
  refine ⟨m-l,?_⟩
  rw [Int.cast_sub]
  linarith [fixed p hp bp, fixed q hq bq]

end Prefix

namespace OrderFiftyFour
open Prefix

def Readable (i j u v : ℕ) : Prop :=
  ∃ f, RealCopula 54 f ∧ Within 54 low high f ∧
    ∃ x y : ℤ, f i j = x ∧ f u v = y

theorem joint_pair (i j u v a b : ℕ) (p : Pair) (m : p ∈ plans)
    (h : mass p i j = 2*a ∧ mass p u v = 2*b) : Readable i j u v := by
  refine ⟨board p,each_board m,board_within m,a,b,?_,?_⟩
  · simp [board,h.1]
  · simp [board,h.2]

theorem each_pair :
    Readable 8 48 22 32 ∧ Readable 8 48 38 21 ∧ Readable 22 32 38 21 := by
  exact ⟨joint_pair _ _ _ _ 5 9 (plans[1]'(by decide)) (by decide) (by decide +kernel),
    joint_pair _ _ _ _ 5 14 (plans[0]'(by decide)) (by decide) (by decide +kernel),
    joint_pair _ _ _ _ 10 14 (plans[4]'(by decide)) (by decide) (by decide +kernel)⟩

theorem no_triple :
    ¬ ∃ f, RealCopula 54 f ∧ Within 54 low high f ∧
      ∃ x y z : ℤ, f 8 48 = x ∧ f 22 32 = y ∧ f 38 21 = z := by
  rintro ⟨f,h,w,x,y,z,i,j,k⟩
  have m := (hidden_halves h w).2
  rw [i,j,k] at m
  have eq : 2*(x+y-z) = 1 := by exact_mod_cast m
  omega

end OrderFiftyFour
