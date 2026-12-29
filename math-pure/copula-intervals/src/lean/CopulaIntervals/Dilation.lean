module

public import CopulaIntervals.Certificate

@[expose] public section

namespace OrderFiftyFour
open Prefix

/-- A genuine integer solution, with all four margins, all rectangle inequalities
    and the scaled bounds. Values off the finite square are irrelevant. -/
def Whole (k : ℤ) (g : Grid ℤ) : Prop :=
  (∀ i, i ≤ 54 → g 0 i = 0 ∧ g i 0 = 0 ∧ g i 54 = k*i ∧ g 54 i = k*i) ∧
  (∀ i j u v, i ≤ j → j ≤ 54 → u ≤ v → v ≤ 54 → g i v + g j u ≤ g i u + g j v) ∧
  (∀ i j, i ≤ 54 → j ≤ 54 → k*low i j ≤ g i j ∧ g i j ≤ k*high i j)

theorem rescale {k : ℤ} (hk : 0 < k) {g : Grid ℤ} (h : Whole k g) :
    RealCopula 54 (fun i j => (g i j:ℝ) / k) ∧ Within 54 low high (fun i j => (g i j:ℝ) / k) := by
  have pos : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨u,v,x,y⟩ := h.1 i hi
    simp only [u,v,x,y,Int.cast_zero,zero_div,Int.cast_mul,Int.cast_natCast]
    simp [mul_comm (k:ℝ),pos.ne']
  · intro i j u v a b c d
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.2.1 i j u v a b c d) pos.le
  · intro i j a b
    have t := h.2.2 i j a b
    rw [le_div_iff₀ pos,div_le_iff₀ pos,mul_comm _ (k:ℝ),mul_comm _ (k:ℝ)]
    exact_mod_cast t

theorem even_necessary {k : ℤ} (hk : 0 < k) {g : Grid ℤ} (h : Whole k g) :
    2 ∣ k := by
  obtain ⟨x,y⟩ := rescale hk h
  have m := (hidden_halves x y).2
  have z : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← add_div,← sub_div,← mul_div_assoc,div_eq_iff z,one_mul] at m
  exact ⟨g 8 48 + g 22 32 - g 38 21,by exact_mod_cast m.symm⟩

theorem even_sufficient {k : ℤ} (hk : 0 < k) (h : 2 ∣ k) :
    ∃ g, Whole k g := by
  obtain ⟨t,rfl⟩ := h
  have ht : 0 ≤ t := by omega
  obtain ⟨p,hp,_⟩ := (integer_limits (show 0 ≤ 54 by decide) (show 0 ≤ 54 by decide)).2.1
  have q := each_board hp
  let m : Grid ℤ := fun i j => mass p i j
  refine ⟨fun i j => t*m i j,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,b,c,d⟩ := q.1 i hi
    unfold board at a b c d
    have z : m 0 i = 0 := by dsimp [m]; exact_mod_cast (show (mass p 0 i:ℝ) = 0 by linarith)
    have w : m i 0 = 0 := by dsimp [m]; exact_mod_cast (show (mass p i 0:ℝ) = 0 by linarith)
    have x : m i 54 = 2*i := by dsimp [m]; exact_mod_cast (show (mass p i 54:ℝ) = 2*i by linarith)
    have y : m 54 i = 2*i := by dsimp [m]; exact_mod_cast (show (mass p 54 i:ℝ) = 2*i by linarith)
    dsimp only
    rw [z,w,x,y]
    exact ⟨by ring,by ring,by ring,by ring⟩
  · intro i j u v a b c d
    have e := q.2 i j u v a b c d
    unfold board at e
    have z : m i v + m j u ≤ m i u + m j v := by
      dsimp [m]
      exact_mod_cast (show (mass p i v:ℝ)+mass p j u ≤ mass p i u+mass p j v by linarith)
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left z ht
  · intro i j a b
    have e := (integer_limits a b).1 p hp
    rw [mul_comm 2, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left e.1 ht,mul_le_mul_of_nonneg_left e.2 ht⟩

theorem exact_scales {k : ℤ} (hk : 0 < k) :
    (∃ g, Whole k g) ↔ 2 ∣ k :=
  ⟨fun ⟨_,h⟩ => even_necessary hk h,even_sufficient hk⟩

end OrderFiftyFour
