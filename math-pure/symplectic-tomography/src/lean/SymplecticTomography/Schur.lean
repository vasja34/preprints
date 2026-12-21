import SymplecticTomography.Decoder

/-! The block formulas for the column inverse, including the empty tail. -/
noncomputable section
open Matrix

namespace SymplecticTomography
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Sq ι}

def crossBlock (A : Sq ι) (I : Finset ι) : Matrix I (↥Iᶜ) ℝ :=
  A.submatrix Subtype.val Subtype.val

def schurBlock (A : Sq ι) (I : Finset ι) : Sq (↥Iᶜ) :=
  principal A Iᶜ - (crossBlock A I)ᵀ * (principal A I)⁻¹ * crossBlock A I

theorem split_dot (I : Finset ι) (u v : Vec ι) :
    u ⬝ᵥ v = restrictVec I u ⬝ᵥ restrictVec I v +
             restrictVec Iᶜ u ⬝ᵥ restrictVec Iᶜ v := by
  unfold dotProduct
  rw [← Finset.sum_add_sum_compl I (fun i => u i * v i),
    Finset.sum_subtype I (p := (· ∈ I)) (fun _ => Iff.rfl),
    Finset.sum_subtype Iᶜ (p := (· ∈ Iᶜ)) (fun _ => Iff.rfl)]
  rfl

theorem split_read (A : Sq ι) (I : Finset ι) (w : Vec ι) :
    restrictVec I (A *ᵥ w) =
      principal A I *ᵥ restrictVec I w + crossBlock A I *ᵥ restrictVec Iᶜ w :=
  funext fun i => split_dot I (A i.val) w

theorem split_tail (hA : A.PosDef) (I : Finset ι) (w : Vec ι) :
    restrictVec Iᶜ (A *ᵥ w) =
      (crossBlock A I)ᵀ *ᵥ restrictVec I w + principal A Iᶜ *ᵥ restrictVec Iᶜ w := by
  funext i
  have he : restrictVec I (A i.val) = (crossBlock A I)ᵀ i :=
    funext fun k => entry_symm hA k.val i.val
  have hs := split_dot I (A i.val) w
  rw [he] at hs
  exact hs

theorem solve_head (hA : A.PosDef) (I : Finset ι) (w : Vec ι) :
    restrictVec I w = (principal A I)⁻¹ *ᵥ
      (restrictVec I (A *ᵥ w) - crossBlock A I *ᵥ restrictVec Iᶜ w) := by
  rw [split_read, add_sub_cancel_right, mulVec_mulVec,
    nonsing_inv_mul _ (det_unit (principal_pos hA I)), one_mulVec]

theorem schur_residual (hA : A.PosDef) (I : Finset ι) (z : Vec ι) :
    let w := residual A I z
    restrictVec I w = -((principal A I)⁻¹ *ᵥ (crossBlock A I *ᵥ restrictVec Iᶜ z)) ∧
    restrictVec Iᶜ w = restrictVec Iᶜ z ∧
    pair A w w = pair (schurBlock A I) (restrictVec Iᶜ z) (restrictVec Iᶜ z) := by
  let w := residual A I z
  have h₀ : restrictVec I (A *ᵥ w) = 0 := funext fun i => residual_read hA z i.property
  have h₁ : restrictVec Iᶜ w = restrictVec Iᶜ z :=
    funext fun i => residual_off A z (Finset.mem_compl.mp i.property)
  have h₂ := solve_head hA I w
  rw [h₀, h₁, zero_sub, mulVec_neg] at h₂
  refine ⟨h₂,h₁,?_⟩
  change w ⬝ᵥ A *ᵥ w = _
  rw [split_dot I, h₀, dotProduct_zero, zero_add, split_tail hA, h₁, h₂,
    mulVec_neg, neg_add_eq_sub, pair, schurBlock, sub_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

theorem schur_column (hA : A.PosDef) (I : Finset ι) (c : ℝ) (z r : Vec ι) :
    let t := recoveredScale A I c z r
    restrictVec I (decodeColumn A I c z r) =
      (principal A I)⁻¹ *ᵥ (t • restrictVec I r - crossBlock A I *ᵥ restrictVec Iᶜ z) := by
  dsimp only
  rw [mulVec_sub, mulVec_smul]
  have hl : restrictVec I (liftVec A I r) = (principal A I)⁻¹ *ᵥ restrictVec I r :=
    funext fun i => extend_at i.property _
  have hr := (schur_residual hA I z).1
  rw [decodeColumn, show ∀ (u v : Vec ι) (t : ℝ), restrictVec I (u + t • v) =
    restrictVec I u + t • restrictVec I v from fun _ _ _ => rfl, hr, hl, neg_add_eq_sub]

end SymplecticTomography
