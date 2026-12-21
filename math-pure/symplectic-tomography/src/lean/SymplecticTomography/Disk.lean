import SymplecticTomography.Four

/-! A moving ellipsoid is an open unit ball in suitable linear coordinates.
In the worked example the second block is a disk. -/
noncomputable section
open Matrix Set Real

namespace SymplecticTomography

theorem ball_coordinates {ι : Type} [Fintype ι] [DecidableEq ι] {A : Sq ι}
    (ha : A.PosDef) (I : Finset ι) :
    ∃ R : Sq I, IsUnit R ∧ ∀ r, radiusSq A I r = ∑ i, ((R *ᵥ restrictVec I r) i)^2 := by
  obtain ⟨R,hu,he⟩ := gram_factor (principal_pos ha I).inv
  refine ⟨R,hu,fun r => ?_⟩
  rw [radiusSq,he,pair, ← Matrix.mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp only [dotProduct,sq]

theorem lift_one {ι : Type} [Fintype ι] [DecidableEq ι] (I : Finset ι)
    (r : Vec ι) (i : ι) : liftVec 1 I r i = if i ∈ I then r i else 0 := by
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi]
    simpa using lift_read PosDef.one r hi
  · rw [ite_eq_right hi,liftVec,extend_off hi]

namespace Four

theorem radii (r : Vec I) :
    radiusSq 1 (headSet 0) r = (r 0)^2 ∧
    radiusSq 1 (headSet 1) r = (r 0)^2 + (r 1)^2 := by
  rw [← lift_energy PosDef.one,← lift_energy PosDef.one]
  norm_num [pair,dotProduct, Fin.sum_univ_two, lift_one, I, sq]

theorem tail_term (z : Vec I) :
    numerator 1 (headSet 0) 1 z = 1 + (z 1)^2 ∧ numerator 1 (headSet 1) 1 z = 1 := by
  norm_num [numerator, residual, pair, dotProduct,Fin.sum_univ_two, lift_one, I,sq]

theorem recovered :
    let G := matrix 1 2
    let z := S 1 2
    radiusSq 1 (headSet 1) (columnCode G 1) = 5/6 ∧
    radiusSq 1 (headSet 0) (columnCode G 0) = 1/3 ∧
    recoveredScale 1 (headSet 1) 1 0 (columnCode G 1) = √6 ∧
    recoveredScale 1 (headSet 0) 1 (z.col 0) (columnCode G 0) = √3 := by
  obtain ⟨a,b,c,_⟩ := mixed_data
  dsimp only
  have h₁ : radiusSq 1 (headSet 1) (columnCode (matrix 1 2) 1) = 5/6 := by
    rw [(radii _).2,a,b,div_pow,div_pow,sq_sqrt (by norm_num)]
    norm_num
  have h₂ : radiusSq 1 (headSet 0) (columnCode (matrix 1 2) 0) = 1/3 := by
    rw [(radii _).1,c,div_pow,sq_sqrt (by norm_num)]
    norm_num
  refine ⟨h₁,h₂,?_,?_⟩ <;>
    norm_num [recoveredScale,h₁,h₂,(tail_term _).1,(tail_term _).2,S]

theorem outside (r : I → Vec I) (h₁ : r 1 0 = 4/5) (h₂ : r 1 1 = 4/5) :
    radiusSq 1 (headSet 1) (r 1) = 32/25 ∧ ¬∃ G, represents 1 r G := by
  have he : radiusSq 1 (headSet 1) (r 1) = 32/25 := by norm_num [(radii _).2,h₁,h₂]
  refine ⟨he,?_⟩
  rintro ⟨G,h⟩
  linarith [(code_necessary h).2 1]

theorem rim (r : I → Vec I) (h₁ : r 1 0 = 3/5) (h₂ : r 1 1 = 4/5) :
    radiusSq 1 (headSet 1) (r 1) = 1 ∧ ¬∃ G, represents 1 r G := by
  have he : radiusSq 1 (headSet 1) (r 1) = 1 := by norm_num [(radii _).2,h₁,h₂]
  refine ⟨he,?_⟩
  rintro ⟨G,h⟩
  exact ((code_necessary h).2 1).ne he

end Four
end SymplecticTomography
