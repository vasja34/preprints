import SymplecticTomography.Scope

/-! Conventions and equivalences used when passing from the labelled questions
to their real scalar formulas. -/
noncomputable section
open Matrix Set Real

namespace SymplecticTomography
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def formMatrix (ι : Type) [DecidableEq ι] : Form ι := fromBlocks 0 1 (-1) 0

omit [Fintype ι] in
theorem form_sign : formMatrix ι = -J ι ℝ := by
  ext i j
  cases i <;> cases j <;> simp [formMatrix,J]

theorem frame_convention (T : Form ι) :
    Tᵀ * formMatrix ι * T = formMatrix ι ↔ T ∈ symplecticGroup ι ℝ := by
  rw [form_sign,Matrix.mul_neg,Matrix.neg_mul,neg_inj,frame_iff]

theorem model_convention (G : Form ι) :
    G ∈ model ι ↔ G.PosDef ∧ G * formMatrix ι * G = formMatrix ι := by
  rw [form_sign,Matrix.mul_neg,Matrix.neg_mul,neg_inj]
  change G.PosDef ∧ G ∈ symplecticGroup ι ℝ ↔ _
  rw [SymplecticGroup.mem_iff]
  exact and_congr_right fun h => by rw [symmetric h]

theorem sheet_pairing (v w : Label ι) :
    pair (formMatrix ι) v w =
      ∑ i, (v (.inl i) * w (.inr i) - v (.inr i) * w (.inl i)) := by
  rw [Finset.sum_sub_distrib]
  simp [formMatrix,pair,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply,sub_eq_add_neg]

theorem plane_angles :
    sector 1 = 1/2 ∧ sector 0 = 1/4 ∧ sector (-1) = 0 := by
  have := pi_pos
  simp only [sector,arccos_one,arccos_zero,arccos_neg_one]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · simp

theorem scalar_equivalence {Q Y : Type} {target : Form ι → Y} {n : ℕ}
    (v : Q → Label ι) (s : Set (Form ι)) (hs : s ⊆ model ι) (l : List Q) :
    (Solves (fun q => tailRank ∘ energy (v q)) target n s ↔
      Solves (fun q => energy (v q)) target n s) ∧
    (Fixed (fun q => tailRank ∘ energy (v q)) target s l ↔
      Fixed (fun q => energy (v q)) target s l) := by
  constructor
  · constructor
    · intro h
      exact h.simulate fun q => ⟨q, fun _ _ _ _ h' => congrArg tailRank h'⟩
    · intro h
      exact h.simulate fun q => ⟨q, fun _ ha _ hb h' =>
        (tail_inj (pair_nonneg (hs ha).1 _) (pair_nonneg (hs hb).1 _)).mp h'⟩
  constructor
  · exact fun h a ha b hb e => h a ha b hb fun q hq => congrArg tailRank (e q hq)
  · exact fun h a ha b hb e => h a ha b hb fun q hq =>
      (tail_inj (pair_nonneg (hs ha).1 _) (pair_nonneg (hs hb).1 _)).mp (e q hq)

omit [Fintype ι] in
theorem ellipsoid_factor (A : Sq ι) (I : Finset ι) (R : Sq I)
    (hf : Rᵀ * R = (principal A I)⁻¹) (r : Vec ι) :
    radiusSq A I r = ∑ i, ((R *ᵥ restrictVec I r) i)^2 := by
  rw [radiusSq,← hf,pair, ← Matrix.mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp only [dotProduct,sq]

theorem move_gap (G : Form ι) (u : Label ι) :
    let D (t : ℝ) := Last.move u t
    energy u ((D 1)ᵀ * G * D 1) + energy u ((D (-1))ᵀ * G * D (-1)) =
      2 * energy u G + 2 * (u ⬝ᵥ u)^2 * energy (formMatrix ι *ᵥ u) G := by
  dsimp only
  rw [energy_congr,energy_congr,Last.move_apply,Last.move_apply,form_sign,neg_mulVec,
    show -(J ι ℝ *ᵥ u) = (-1 : ℝ) • (J ι ℝ *ᵥ u) by simp]
  simp only [energy,pair_add_l,pair_add_r,pair_smul_l,pair_smul_r]
  ring

end SymplecticTomography
