module

public import FlagResolution.Allocate

/-! # From vertex coordinates to normalized dimensions on the finite set -/

@[expose] public section
noncomputable section
namespace FlagResolution.Cells
open Set Scores

variable {S : Finset ℝ} (pos : ∀ a ∈ S, (0:ℝ) < a)
  {r : ℝ} (hr : 0 < r) {x : Vec S} (m : x ∈ (chamber (target S r)).extremePoints ℝ)
include pos hr m

theorem integer_levels : ∃ k : ℕ, 0 < k ∧ k ≤ 3^S.card ∧ ∃ z : S → ℕ,
    Antitone z ∧ (∀ i, z i ≤ k) ∧ ∀ i, k*x i = z i := by
  obtain ⟨k,a,b,z,h⟩ := denominator m
  have box := coordinates (target_box pos hr) m.1
  have t (i : S) : k*x i = ((z i).toNat:ℝ) := by
    have f : 0 ≤ (z i:ℝ) := (h i) ▸ mul_nonneg (Nat.cast_nonneg _) (box.1 i)
    rw [h,← Int.cast_natCast,Int.toNat_of_nonneg (by exact_mod_cast f)]
  have u (i : S) : (z i).toNat ≤ k := by
    have v : k*x i ≤ (k:ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) (box.2 i)
    rw [t] at v
    exact_mod_cast v
  refine ⟨k,a,by simpa using b,fun i => (z i).toNat,?_,u,t⟩
  intro i j l
  have v := mul_le_mul_of_nonneg_left (respects hr m.1 l) (Nat.cast_nonneg (α := ℝ) k)
  rw [t,t] at v
  exact_mod_cast v

def Listed {S : Finset ℝ} (x : Vec S) :=
  ∃ k : ℕ, 0 < k ∧ k ≤ 3^S.card ∧ ∃ z : S → ℕ,
    Antitone z ∧ (∀ i, z i ≤ k) ∧ ∀ i, k*x i = z i

omit hr m in
theorem lift (K : Type) [Field K] (c : Listed x) :
    ∃ w : Draw, w.scalars = ⟨K,inferInstance⟩ ∧ w.dim ≤ 2*3^S.card ∧
      ∀ i, i.onSet (cuts S) → w.read i = clipped (fraction x) i := by
  obtain ⟨k,a,b,z,ord,u,e⟩ := c
  obtain ⟨v,zero,f⟩ := marks pos z ord a u
  have l : (0:ℝ) < k := by exact_mod_cast a
  refine ⟨Poly.draw K (by omega : 0 < 2*k) (paired v),rfl,by rw [Poly.draw_dim]; omega,?_⟩
  intro i hi
  rw [Poly.read]
  apply same_cuts i hi
  intro t ht
  rcases ht with rfl|ht
  · rw [zero,fraction_zero pos]
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at ht
    let j : S := ⟨t,ht⟩
    change (paired v).frac j = fraction x j
    rw [(f j).1,← e,fraction_pos pos]
    field_simp
  rw [abs_of_nonpos p] at ht
  have d := (f ⟨-t,ht⟩).2
  rw [← e] at d
  have c := fraction_neg pos x ⟨-t,ht⟩
  simp only [neg_neg] at d c
  rw [d,c]
  field_simp

end FlagResolution.Cells
