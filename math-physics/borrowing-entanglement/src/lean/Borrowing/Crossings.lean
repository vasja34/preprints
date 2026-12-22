module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A cosine can leave a fixed upper level only once per turn. -/
noncomputable section
namespace Borrowing
open Real Finset

def exitFlag (t x y : ℝ) : ℝ := if t ≤ x ∧ y < t then 1 else 0
def turns (h u : ℝ) : ℝ := (⌈(u-arccos h)/(2*π)⌉ : ℤ)

theorem cross_mark {t u θ : ℝ} (ht : t ≤ cos u) (ht' : cos (u+θ) < t) (hθ : 0 ≤ θ) :
    ∃ k : ℤ, u ≤ arccos t + k*(2*π) ∧ arccos t + k*(2*π) < u+θ := by
  have hp := pi_pos
  let k := ⌊(u+π)/(2*π)⌋
  have h1 : (k:ℝ) ≤ (u+π)/(2*π) := Int.floor_le _
  have h2 : (u+π)/(2*π) < (k:ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  have ha : |u-k*(2*π)| ≤ π := abs_le.mpr ⟨by linarith,by linarith⟩
  have hb : |u-k*(2*π)| ≤ arccos t := by
    rw [← arccos_cos (abs_nonneg _) ha,cos_abs,cos_sub_int_mul_two_pi]
    exact arccos_le_arccos ht
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  refine ⟨k,by linarith,?_⟩
  by_contra! h
  have hc : |u+θ-k*(2*π)| ≤ arccos t := abs_le.mpr ⟨by linarith,by linarith⟩
  have hd := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (arccos_le_pi _) hc
  rw [cos_abs,cos_sub_int_mul_two_pi,cos_arccos ((neg_one_le_cos _).trans ht'.le)
    (ht.trans (cos_le_one _))] at hd
  exact ht'.not_ge hd

theorem exit_turns (t u : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    exitFlag t (cos u) (cos (u+θ)) ≤ turns t (u+θ)-turns t u := by
  have hp := pi_pos
  unfold exitFlag turns
  split
  next h =>
    obtain ⟨k,h1,h2⟩ := cross_mark h.1 h.2 hθ
    have hu : ⌈(u-arccos t)/(2*π)⌉ ≤ k := Int.ceil_le.mpr
      ((div_le_iff₀ (by positivity)).mpr (by linarith))
    have hv : k < ⌈(u+θ-arccos t)/(2*π)⌉ := Int.lt_ceil.mpr
      ((lt_div_iff₀ (by positivity)).mpr (by linarith))
    have he := Int.add_one_le_of_lt (lt_of_le_of_lt hu hv)
    apply le_sub_iff_add_le'.mpr
    exact_mod_cast he
  next =>
    apply sub_nonneg.mpr
    exact Int.cast_le.mpr (Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) (by positivity)))

theorem count_exits (t u : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (N : ℕ) :
    ∑ j ∈ range N, exitFlag t (cos (u+j*θ)) (cos (u+(j+1:ℕ)*θ)) ≤
      N*(θ/(2*π)) + 1 := by
  let f := fun j : ℕ => turns t (u+j*θ)
  have h : ∀ j : ℕ, exitFlag t (cos (u+j*θ)) (cos (u+(j+1:ℕ)*θ)) ≤ f (j+1)-f j := by
    intro j
    dsimp only [f]
    rw [show u+(j+1:ℕ)*θ = (u+j*θ)+θ by push_cast; ring]
    exact exit_turns _ _ hθ
  apply (sum_le_sum fun j _ => h j).trans
  rw [sum_range_sub]
  simp only [f,turns,Nat.cast_zero,zero_mul,add_zero]
  have hl := Int.le_ceil ((u-arccos t)/(2*π))
  have hu := Int.ceil_lt_add_one ((u+N*θ-arccos t)/(2*π))
  simp only [div_eq_mul_inv] at hl hu ⊢
  linarith only [hl,hu]

def oscillation (x y u : ℝ) := cos u*x + sin u*y

theorem oscillation_exits (t x y : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (N : ℕ) :
    ∑ j ∈ range N, exitFlag t (oscillation x y (j*θ)) (oscillation x y ((j+1:ℕ)*θ)) ≤
      N*(θ/(2*π)) + 1 := by
  let z : ℂ := ⟨x,y⟩
  have e : ∀ u, oscillation x y u = ‖z‖*cos (-z.arg+u) := by
    intro u
    rw [oscillation,cos_add,cos_neg,sin_neg,mul_sub,neg_mul,mul_neg,← mul_assoc,← mul_assoc,
      Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
    change _ = x * cos u - -(y * sin u)
    ring
  have hπ := pi_pos
  rcases (norm_nonneg z).eq_or_lt with h|h
  · simp only [e,← h,zero_mul,exitFlag]
    have hn : ¬(t ≤ 0 ∧ 0 < t) := fun v => v.2.not_ge v.1
    simp only [ite_eq_right hn,sum_const_zero]
    positivity
  have hf : ∀ u v, exitFlag t (oscillation x y u) (oscillation x y v) =
      exitFlag (t/‖z‖) (cos (-z.arg+u)) (cos (-z.arg+v)) := by
    intro u v
    simp only [exitFlag,e,div_le_iff₀' h,lt_div_iff₀' h]
  simp only [hf]
  exact count_exits _ _ hθ N

end Borrowing
