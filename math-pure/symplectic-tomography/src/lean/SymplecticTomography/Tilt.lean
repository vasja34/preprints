import SymplecticTomography.Practice

/-! Two first unit arrows with a variable angle. The score pair is held fixed. -/
noncomputable section
open Matrix Real Set
namespace SymplecticTomography.Four

def axes (c : ℝ) : Sq I := !![1,c;c,1]

theorem axes_pos {c : ℝ} (hc : c^2 < 1) : (axes c).PosDef := by
  have he : (axes c)ᵀ = axes c := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr he)
  intro v hv
  have h : 0 < (v 0+c*v 1)^2 + (1-c^2)*(v 1)^2 := by
    by_cases hz : v 1 = 0
    · have hn : v 0 ≠ 0 := by
        intro h
        apply hv
        funext i
        fin_cases i <;> first | exact h | exact hz
      simpa [hz] using sq_pos_of_ne_zero hn
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hc) (sq_pos_of_ne_zero hz))
  norm_num [I,axes,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  convert h using 1
  ring

theorem axes_radii {c : ℝ} (hc : c^2 < 1) (r : Vec I) :
    radiusSq (axes c) (headSet 0) r = (r 0)^2 ∧
    radiusSq (axes c) (headSet 1) r =
    ((r 0)^2 + (r 1)^2 - 2*c*r 0*r 1)/(1-c^2) := by
  have ha := axes_pos hc
  have hd : 1-c^2 ≠ 0 := (sub_pos.mpr hc).ne'
  let u : Vec I := ![r 0,0]
  have hu : liftVec (axes c) (headSet 0) r = u := by
    apply principal_unique ha (I := headSet 0)
    · intro i hi
      rw [liftVec,extend_off hi]
      fin_cases i <;> first | rfl | exact absurd (by decide) hi
    · intro i hi
      rw [lift_read ha r hi]
      fin_cases i <;> first | exact absurd hi (by decide) |
        norm_num [u,I,axes,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  let v : Vec I := ![(r 0-c*r 1)/(1-c^2),(r 1-c*r 0)/(1-c^2)]
  have hread : axes c *ᵥ v = r := by
    funext i
    fin_cases i <;> norm_num [v,I,axes,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
      field_simp <;> ring
  have hv : liftVec (axes c) (headSet 1) r = v := by
    apply principal_unique ha (I := headSet 1)
    · intro i hi
      fin_cases i <;> exact absurd (by decide) hi
    · intro i hi
      rw [lift_read ha r hi,hread]
  rw [← lift_energy ha,← lift_energy ha,hu,hv,pair,pair,hread]
  constructor
  · norm_num [u,I,axes,Matrix.mulVec,dotProduct,Fin.sum_univ_two,sq]
  · norm_num [v,I,dotProduct,Fin.sum_univ_two]
    ring

def clues (p q : ℝ) : I → Vec I := ![![1/√3,0],![p,q]]

/-- Both existence and unique recovery, with the same first score on every trial. -/
theorem tilted {c : ℝ} (hc : c^2 < 1) (p q : ℝ) :
    ((∃ G, represents (axes c) (clues p q) G) ↔
      p^2 + q^2 - 2*c*p*q < 1-c^2) ∧
    ((∃! G, represents (axes c) (clues p q) G) ↔
      p^2 + q^2 - 2*c*p*q < 1-c^2) := by
  have he : (∃! G, represents (axes c) (clues p q) G) ↔
      p^2 + q^2 - 2*c*p*q < 1-c^2 := by
    rw [exact_image,admissible,and_iff_right (axes_pos hc)]
    constructor
    · intro h
      have hh := h 1
      rw [(axes_radii hc _).2,div_lt_iff₀ (sub_pos.mpr hc),one_mul] at hh
      exact hh
    · intro h i
      fin_cases i
      · change radiusSq (axes c) (headSet 0) (clues p q 0) < 1
        rw [(axes_radii hc _).1]
        norm_num [clues,div_pow,sq_sqrt]
      · change radiusSq (axes c) (headSet 1) (clues p q 1) < 1
        rw [(axes_radii hc _).2,div_lt_iff₀ (sub_pos.mpr hc),one_mul]
        exact h
  refine ⟨⟨?_,fun h => (he.mpr h).exists⟩,he⟩
  rintro ⟨G,hg⟩
  have hh := (code_necessary hg).2 1
  rw [(axes_radii hc _).2,div_lt_iff₀ (sub_pos.mpr hc),one_mul] at hh
  exact hh

theorem projected {c : ℝ} (hc : c^2 < 1) (p q : ℝ) :
    let v := (q-c*p)/√(1-c^2)
    c^2 + (√(1-c^2))^2 = 1 ∧ c*p+√(1-c^2)*v = q ∧
    radiusSq (axes c) (headSet 1) ![p,q] = p^2+v^2 := by
  have hh := sub_pos.mpr hc
  dsimp only
  rw [sq_sqrt hh.le,mul_div_cancel₀ _ (sqrt_pos.mpr hh).ne',
    (axes_radii hc _).2,div_pow,sq_sqrt hh.le]
  refine ⟨by ring,by ring,?_⟩
  change (p^2+q^2-2*c*p*q)/(1-c^2) = _
  field_simp
  ring

theorem tilted_examples :
    cos (π/2) = 0 ∧ cos (π/3) = 1/2 ∧
    (¬∃ G, represents (axes 0) (clues (4/5) (4/5)) G) ∧
    (∃! G, represents (axes (1/2)) (clues (4/5) (4/5)) G) ∧
    (∃! G, represents (axes 0) (clues (3/5) (-3/5)) G) ∧
    (¬∃ G, represents (axes (1/2)) (clues (3/5) (-3/5)) G) ∧
    radiusSq (axes (1/2)) (headSet 1) ![4/5,4/5] = 64/75 ∧
    radiusSq (axes (1/2)) (headSet 1) ![3/5,-3/5] = 36/25 := by
  have h : (1/2:ℝ)^2 < 1 := by norm_num
  have z : (0:ℝ)^2 < 1 := by norm_num
  rw [(tilted z _ _).1,(tilted h _ _).2,(tilted z _ _).2,(tilted h _ _).1,
    (axes_radii h _).2,(axes_radii h _).2]
  norm_num [cos_pi_div_two,cos_pi_div_three]

/-- The scaled codes checked here really are the three displayed cosines. -/
theorem tilted_scores (G : Form I) (c p q : ℝ) :
    represents (axes c) (clues p q) G ↔
      G ∈ model I ∧ G.toBlocks₁₁ = axes c ∧
      unsector (axisMeet (x 0) (y 0) G) = 1/√3 ∧
      unsector (axisMeet (x 0) (y 1) G) = p ∧
      unsector (axisMeet (x 1) (y 1) G) = q := by
  have ht (hg : G ∈ model I) (hx : G.toBlocks₁₁ = axes c) (j i : I) :
      unsector (axisMeet (x i) (y j) G) = columnCode G j i := by
    have he : G (x i) (x i) = 1 := by
      change G.toBlocks₁₁ i i = _
      rw [hx]
      fin_cases i <;> rfl
    rw [Mixed.axis_sector, sector_left (corr_mem hg.1 (axis_ne _) (axis_ne _)),code_corr hg]
    simp only [x,y] at he ⊢
    rw [he,sqrt_one,one_mul]
  constructor
  · rintro ⟨hg,hx,hr⟩
    refine ⟨hg,hx,?_⟩
    simp only [ht hg hx]
    exact ⟨hr 0 0 le_rfl,hr 1 0 (by decide),hr 1 1 le_rfl⟩
  · rintro ⟨hg,hx,h⟩
    simp only [ht hg hx] at h
    refine ⟨hg,hx,fun j i hi => ?_⟩
    fin_cases j <;> fin_cases i
    · exact h.1
    · exact absurd hi (by decide)
    · exact h.2.1
    · exact h.2.2

/-- The integer numerator used for a grid measured in fifths. -/
theorem tilted_grid (m n : ℤ) :
    radiusSq (axes (1/2)) (headSet 1) ![(m:ℝ)/5,(n:ℝ)/5] =
      ((4*(m^2+n^2-m*n):ℤ):ℝ)/75 ∧
    ((∃! G, represents (axes (1/2)) (clues (m/5) (n/5)) G) ↔
      4*(m^2+n^2-m*n) < 75) := by
  have h : (1/2:ℝ)^2 < 1 := by norm_num
  rw [(axes_radii h _).2,(tilted h _ _).2]
  constructor
  · simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    push_cast
    ring
  · rw [← Int.cast_lt (R := ℝ)]
    push_cast
    constructor <;> intro hs <;> linarith

end SymplecticTomography.Four
