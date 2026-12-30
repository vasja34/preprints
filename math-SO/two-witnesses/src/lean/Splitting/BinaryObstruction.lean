import Splitting.LinkedSix
namespace Splitting.Actions.Witness

theorem phi_two (B : SixMatrix) (h : SixCongruent 2 (sixPoly 1 B) sixZero) :
    (∃ r, B.y=1+2*r) ∧ (∃ r,B.z=1+2*r) ∧ (∃ r, B.w-B.x=1+2*r) := by
  simp only [SixCongruent,sixPoly,sixMul,sixZero] at h
  obtain ⟨⟨d,hd⟩,⟨e,he⟩,_⟩ := h
  have x : ∃ k, B.x*B.x+B.x=2*k := by
    by_cases l : 2 ∣ B.x
    · obtain ⟨k,hk⟩ := l
      exact ⟨k*(B.x+1),by grind⟩
    have a : B.x+1=2*(B.x/2+1) := by omega
    exact ⟨B.x*(B.x/2+1),by grind⟩
  obtain ⟨k,hk⟩ := x
  have oy : ¬ 2 ∣ B.y := by
    rintro ⟨m,hm⟩
    rw [hm, Int.mul_assoc] at hd
    have : 1=2*(d-k-m*B.z) := by omega
    omega
  have oz : ¬ 2 ∣ B.z := by
    rintro ⟨m,hm⟩
    rw [hm,show B.y*(2*m)=2*(B.y*m) by ac_rfl] at hd
    have : 1=2*(d-k-B.y*m) := by omega
    omega
  have ey : B.y=1+2*(B.y/2) := by omega
  refine ⟨⟨_,ey⟩,⟨B.z/2,by omega⟩,⟨e-(B.y/2)*(B.x+B.w+1)-B.x-1,?_⟩⟩
  grind

theorem commuting_two (A B : SixMatrix) (h : SixCongruent 2 (sixPoly 1 B) sixZero)
    (c : SixCongruent 2 (sixMul A B) (sixMul B A)) : SixAllowed 2 A := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := phi_two B h
  simp only [SixCongruent,sixMul] at c
  obtain ⟨⟨d,hd⟩,⟨e,he⟩,_⟩ := c
  rw [six_allowed_iff]
  let j := d+u*A.z-v*A.y+A.z
  have hj : A.y+A.z=2*j := by unfold j; grind
  exact ⟨⟨j,hj⟩,⟨-e+u*(A.x-A.w)+w*A.y+j-2*A.z,by grind⟩⟩

theorem obstruction_at_four (A B : SixMatrix)
    (q : SixCongruent 4 (sixPoly 0 A) sixZero)
    (u : SixCongruent 2 (sixPoly 1 B) sixZero) :
    ¬ SixCongruent 2 (sixMul A B) (sixMul B A) :=
  fun c => six_no_quarter_mod_four A (commuting_two A B u c) q
end Splitting.Actions.Witness
