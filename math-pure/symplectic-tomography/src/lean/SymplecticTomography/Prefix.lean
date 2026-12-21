import SymplecticTomography.Geometry

/-! Elimination on a principal block. Extending by zero lets the last
column and the empty tail use precisely the same identities. -/

noncomputable section
open Matrix Set

namespace SymplecticTomography

section Principal
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Sq ι} {I : Finset ι} {u v w : Vec ι}

def principal (A : Sq ι) (I : Finset ι) : Sq I :=
  A.submatrix Subtype.val Subtype.val

def restrictVec (I : Finset ι) (r : Vec ι) : Vec I := fun i => r i.val

def extendVec (I : Finset ι) (x : Vec I) : Vec ι :=
  fun i => if hi : i ∈ I then x ⟨i, hi⟩ else 0

/-- The supported solution to the principal equations with right hand side r. -/
def liftVec (A : Sq ι) (I : Finset ι) (r : Vec ι) :=
  extendVec I ((principal A I)⁻¹ *ᵥ restrictVec I r)

/-- The squared ellipsoid norm of the reported prefix. -/
def radiusSq (A : Sq ι) (I : Finset ι) (r : Vec ι) : ℝ :=
  pair (principal A I)⁻¹ (restrictVec I r) (restrictVec I r)

/-- Unique completion with prescribed tail and vanishing principal readings. -/
def residual (A : Sq ι) (I : Finset ι) (z : Vec ι) :=
  z - liftVec A I (A *ᵥ z)

omit [Fintype ι] [DecidableEq ι] in
theorem principal_pos (hA : A.PosDef) (I : Finset ι) : (principal A I).PosDef :=
  hA.submatrix Subtype.val_injective

omit [Fintype ι] in
theorem extend_at {i : ι} (hi : i ∈ I) (x : Vec I) : extendVec I x i = x ⟨i, hi⟩ := by
  simp [extendVec, hi]

omit [Fintype ι] in
theorem extend_off {i : ι} (hi : i ∉ I) (x : Vec I) : extendVec I x i = 0 := by
  simp [extendVec, hi]

theorem sum_extend (a : Vec ι) (x : Vec I) :
    extendVec I x ⬝ᵥ a = x ⬝ᵥ restrictVec I a := by
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ I)
      (fun i _ hi => show extendVec I x i * a i = 0 by rw [extend_off hi, zero_mul])]
  rw [Finset.sum_subtype I (p := (· ∈ I)) (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl fun i _ => by rw [extend_at i.property]; rfl

theorem extend_mulVec (A : Sq ι) (x : Vec I) :
    restrictVec I (A *ᵥ extendVec I x) = principal A I *ᵥ x := by
  funext i
  change A i.val ⬝ᵥ extendVec I x = restrictVec I (A i.val) ⬝ᵥ x
  rw [dotProduct_comm, sum_extend, dotProduct_comm]

theorem lift_read (hA : A.PosDef) (r : Vec ι) {i : ι} (hi : i ∈ I) :
    (A *ᵥ liftVec A I r) i = r i := by
  have he : restrictVec I (A *ᵥ liftVec A I r) = restrictVec I r := by
    rw [liftVec, extend_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (det_unit (principal_pos hA I)), one_mulVec]
  exact congrFun he ⟨i, hi⟩

theorem lift_energy (hA : A.PosDef) (I : Finset ι) (r : Vec ι) :
    pair A (liftVec A I r) (liftVec A I r) = radiusSq A I r := by
  have he : restrictVec I (A *ᵥ liftVec A I r) = restrictVec I r :=
    funext fun i => lift_read hA r i.property
  rw [pair, show liftVec A I r ⬝ᵥ A *ᵥ liftVec A I r =
      ((principal A I)⁻¹ *ᵥ restrictVec I r) ⬝ᵥ restrictVec I (A *ᵥ liftVec A I r)
      from sum_extend _ _, he, dotProduct_comm]
  rfl

theorem residual_read (hA : A.PosDef) (z : Vec ι) {i : ι} (hi : i ∈ I) :
    (A *ᵥ residual A I z) i = 0 := by
  rw [residual, mulVec_sub, Pi.sub_apply, lift_read hA _ hi, sub_self]

theorem residual_off (A : Sq ι) (z : Vec ι) {i : ι} (hi : i ∉ I) :
    residual A I z i = z i := by
  rw [residual, Pi.sub_apply, liftVec, extend_off hi, sub_zero]

omit [DecidableEq ι] in
theorem supported_orthogonal (hu : ∀ i ∉ I, u i = 0) (hv : ∀ i ∈ I, (A *ᵥ v) i = 0) :
    pair A u v = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ I
  · rw [hv i hi, mul_zero]
  · rw [hu i hi, zero_mul]

omit [DecidableEq ι] in
theorem principal_unique (hA : A.PosDef) (ht : ∀ i ∉ I, u i = v i)
    (hr : ∀ i ∈ I, (A *ᵥ u) i = (A *ᵥ v) i) : u = v := by
  by_contra h
  have hz : pair A (u - v) (u - v) = 0 := by
    apply supported_orthogonal (I := I)
    · intro i hi
      rw [Pi.sub_apply, ht i hi, sub_self]
    · intro i hi
      rw [mulVec_sub, Pi.sub_apply, hr i hi, sub_self]
  exact (pair_pos hA (sub_ne_zero.mpr h)).ne hz.symm

theorem residual_eq (hA : A.PosDef) (ht : ∀ i ∉ I, u i = v i) :
    residual A I u = residual A I v := by
  apply principal_unique hA (I := I)
  · intro i hi
    rw [residual_off _ _ hi, residual_off _ _ hi, ht i hi]
  · intro i hi
    rw [residual_read hA _ hi, residual_read hA _ hi]

theorem complete_square (hA : A.PosDef) (I : Finset ι) (z r : Vec ι) (t : ℝ) :
    let u := residual A I z + t • liftVec A I r
    pair A u u = pair A (residual A I z) (residual A I z) + t^2 * radiusSq A I r := by
  have he : pair A (liftVec A I r) (residual A I z) = 0 :=
    supported_orthogonal (I := I) (fun _ hi => extend_off hi _) fun _ hi => residual_read hA z hi
  dsimp only
  rw [pair_add_l, pair_add_r, pair_add_r, pair_smul_l, pair_smul_r, pair_smul_l, pair_smul_r,
    pair_comm (symmetric hA) (residual A I z) (liftVec A I r), he, lift_energy hA]
  ring

theorem split_energy (hA : A.PosDef) (I : Finset ι) (u : Vec ι) :
    pair A u u = pair A (residual A I u) (residual A I u) +
      pair A (liftVec A I (A *ᵥ u)) (liftVec A I (A *ᵥ u)) := by
  have h := complete_square hA I u (A *ᵥ u) 1
  simp only [one_smul, one_pow, one_mul] at h
  rw [show residual A I u + liftVec A I (A *ᵥ u) = u from sub_add_cancel _ _] at h
  rw [h, lift_energy hA]

end Principal

end SymplecticTomography

