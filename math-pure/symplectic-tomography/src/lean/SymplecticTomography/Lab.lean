import SymplecticTomography.Parabola
import SymplecticTomography.Disk

/-! Formulas behind the movable plane and the open disk. -/
noncomputable section
open Matrix Real Set
namespace SymplecticTomography
namespace Plane

def scaled (a b : ℝ) := stretch (fun _ => a) (sample b)

theorem scaled_mem {a : ℝ} (ha : 0 < a) (b : ℝ) : scaled a b ∈ model I :=
  stretch_model (fun _ => ha) (sample_mem b)

theorem scaled_entries {a : ℝ} (ha : 0 < a) (b : ℝ) :
    scaled a b x x = a^2 ∧ scaled a b x y = b ∧ scaled a b y y = (1+b^2)/a^2 := by
  simp only [scaled,stretch_entry,first,cross,second,factors,x,y,Sum.elim_inl,Sum.elim_inr]
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem scaled_rank {a : ℝ} (ha : 0 < a) (b : ℝ) :
    axisMeet x y (scaled a b) = (π/2 + arctan b)/(2*π) :=
  (stretch_angles (fun _ => ha) (sample_mem b) _ _).trans (sample_rank b)

theorem sum_length {a : ℝ} (ha : 0 < a) (b : ℝ) :
    energy (axis x + axis y) (scaled a b) = (1 + (a^2+b)^2)/a^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := scaled_entries ha b
  rw [energy_add (symmetric (scaled_mem ha b).1),energy_axis,energy_axis,pair_axis,h₁,h₂,h₃]
  field_simp
  ring

theorem sum_corr {a : ℝ} (ha : 0 < a) (b : ℝ) :
    corr (axis x) (axis x + axis y) (scaled a b) = (a^2 + b)/√(1+(a^2+b)^2) := by
  obtain ⟨h₁,h₂,_⟩ := scaled_entries ha b
  rw [corr,pair_add_r,pair_axis,pair_axis,lengthOf,lengthOf,energy_axis,
    sum_length ha,h₁,h₂,sqrt_div (by positivity),sqrt_sq ha.le,mul_div_cancel₀ _ ha.ne']

theorem sum_rank {a : ℝ} (ha : 0 < a) (b : ℝ) :
    overlap (axis x) (axis x + axis y) (scaled a b) = (π/2 + arctan (a^2+b))/(2*π) := by
  rw [overlap,ite_eq_right (axis_ne x),ite_eq_right (sum_ne (show x ≠ y by simp [x,y])),
    sum_corr ha,← sample_corr,← Mixed.axis_sector,sample_rank]

/-- Exact display data for the two positive shears at horizontal lengths 1 and 2. -/
theorem scale_example :
    scaled 2 1 x x = 4 ∧ scaled 2 1 y y = 1/2 ∧ scaled 2 1 x y = 1 ∧
    axisMeet x y (scaled 2 1) = 3/8 ∧ energy (axis x + axis y) (scaled 2 1) = 13/2 ∧
    corr (axis x) (axis x + axis y) (scaled 2 1) = 5/√26 := by
  have hp : (0 : ℝ) < 2 := by norm_num
  obtain ⟨h₁,h₂,h₃⟩ := scaled_entries hp 1
  norm_num [h₁,h₂,h₃,sum_length hp,sum_corr hp,scaled_rank hp,arctan_one]
  have := pi_pos
  field_simp
  ring

theorem plane_family (G : Form I) (hg : G ∈ model I) :
    G = scaled (√(G x x)) (G x y) := by
  have h := hg.1.diag_pos (i := x)
  have ha := sqrt_pos.mpr h
  have hh := (scaled_mem ha (G x y)).1
  obtain ⟨h₁,h₂,h₃⟩ := scaled_entries ha (G x y)
  rw [sq_sqrt h.le] at h₁ h₃
  have hy : (scaled (√(G x x)) (G x y)) y y = G y y := by
    rw [h₃,div_eq_iff h.ne']
    nlinarith [area hg]
  have hp := (entry_symm hh x y).trans (h₂.trans (entry_symm hg.1 x y).symm)
  ext i j
  cases i <;> cases j <;>
    simpa only [Subsingleton.elim (α := Fin 1) _ 0] using
      (by first | exact h₁.symm | exact h₂.symm | exact hy.symm | exact hp.symm)

end Plane

namespace Four

theorem disk (r : I → Vec I) :
    (∃! G, represents 1 r G) ↔ (r 0 0)^2 < 1 ∧ (r 1 0)^2 + (r 1 1)^2 < 1 := by
  rw [exact_image,admissible, and_iff_right PosDef.one]
  constructor
  · intro h
    exact ⟨by rw [← (radii _).1]; exact h 0, by rw [← (radii _).2]; exact h 1⟩
  · rintro ⟨ha,hb⟩ j
    fin_cases j
    · rw [← (radii (r 0)).1] at ha; exact ha
    · rw [← (radii (r 1)).2] at hb; exact hb

end Four
end SymplecticTomography
