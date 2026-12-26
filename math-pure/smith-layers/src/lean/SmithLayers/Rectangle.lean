module

public import SmithLayers.Rank

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

/-! Recover genuine integral coordinates on the target. A relation between
two row systems alone must not be mistaken for a choice of output basis. -/

variable {B D E : Type} [Fintype B] [Fintype D] [Fintype E]
  [DecidableEq B] [DecidableEq D]

abbrev Active (q : D → ℤ) := {i : D // q i ≠ 0}

def scaled (q : D → ℤ) (x : D → ℤ) (i : Active q) : ℤ := q i.val * x i.val

/-- Independent integral bases on the source and target. The second
output block contains exactly the unused rows. -/
def Rectangular (M : Matrix E B ℤ) (q : D → ℤ) : Prop :=
  ∃ (v : (D → ℤ) ≃ₗ[ℤ] (B → ℤ)) (s : ℕ)
    (u : (E → ℤ) ≃ₗ[ℤ] ((Active q → ℤ) × (Fin s → ℤ))),
    ∀ x, u (M.mulVec (v x)) = (scaled q x, 0)

/-- The labels have no privileged order. Sorting by divisibility gives
the ordinary positive list, followed by the unused positions. -/
def OrderedFactors (q : D → ℤ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ ∀ i j, q i ∣ q j ∨ q j ∣ q i

def Smith (M : Matrix E B ℤ) (q : D → ℤ) : Prop :=
  Rectangular M q ∧ OrderedFactors q

def fromPair (V : Matrix B D ℤ) (W : Matrix D B ℤ) (v : V * W = 1) (w : W * V = 1) :
    (D → ℤ) ≃ₗ[ℤ] (B → ℤ) where
  toLinearMap := V.mulVecLin
  invFun := W.mulVec
  left_inv x := by change W.mulVec (V.mulVec x) = x; rw [Matrix.mulVec_mulVec, w, Matrix.one_mulVec]
  right_inv x := by change V.mulVec (W.mulVec x) = x; rw [Matrix.mulVec_mulVec, v, Matrix.one_mulVec]

def decompose {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (j : A →ₗ[ℤ] C) (r : C →ₗ[ℤ] A) (e : ∀ a, r (j a) = a) :
    C ≃ₗ[ℤ] A × LinearMap.ker r where
  toFun y := ⟨r y,⟨y - j (r y),by rw [LinearMap.mem_ker, map_sub, e, sub_self]⟩⟩
  invFun x := j x.1 + x.2.val
  left_inv y := by simp
  right_inv := by
    rintro ⟨a,⟨b,t⟩⟩
    rw [LinearMap.mem_ker] at t
    simp [e,t]
  map_add' x y := by
    apply Prod.ext
    · exact map_add r _ _
    apply Subtype.ext
    change x + y - j (r (x+y)) = (x - j (r x)) + (y - j (r y))
    rw [map_add, map_add]
    abel
  map_smul' c x := by
    apply Prod.ext
    · exact map_smul r _ _
    apply Subtype.ext
    change c • x - j (r (c • x)) = c • (x - j (r x))
    rw [map_smul, map_smul, smul_sub]

theorem complete_split {A C : Type} [AddCommGroup A] [AddCommGroup C]
    [Module.Finite ℤ C] [Module.IsTorsionFree ℤ C]
    (j : A →ₗ[ℤ] C) (r : C →ₗ[ℤ] A) (e : ∀ a, r (j a) = a) :
    ∃ (s : ℕ) (u : C ≃ₗ[ℤ] A × (Fin s → ℤ)), ∀ a, u (j a) = (a,0) := by
  let K := LinearMap.ker r
  let _ : Module.Free ℤ K := Module.free_of_finite_type_torsion_free'
  let b := (Module.finBasis ℤ K).equivFun
  refine ⟨_, (decompose j r e).trans ((LinearEquiv.refl ℤ A).prodCongr b), ?_⟩
  intro a
  have z : decompose j r e (j a) = (a,0) := by
    apply Prod.ext
    · exact e a
    apply Subtype.ext
    change j a - j (r (j a)) = 0
    rw [e,sub_self]
  rw [LinearEquiv.trans_apply,z]
  simp

omit [DecidableEq B] in
theorem active_inverse {q : D → ℤ} {X : Matrix D E ℤ} {Y : Matrix E D ℤ}
    (a : X * (Y * Matrix.diagonal q) = Matrix.diagonal q) :
    X.submatrix (fun i : Active q => i.val) id *
      Y.submatrix id (fun i : Active q => i.val) = 1 := by
  rw [← Matrix.submatrix_mul X Y _ id _ Function.bijective_id]
  rw [← Matrix.mul_assoc] at a
  ext i j
  apply mul_right_cancel₀ j.property
  have e := congrArg (fun Z => Z i.val j.val) a
  rw [Matrix.mul_diagonal] at e
  rw [Matrix.submatrix_apply, e, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, show i.val ≠ j.val from fun t => h (Subtype.ext t)]

omit [DecidableEq B] in
omit [Fintype E] in
theorem active_image (Y : Matrix E D ℤ) (q : D → ℤ) (x : D → ℤ) :
    (Y * Matrix.diagonal q).mulVec x =
      (Y.submatrix id (fun i : Active q => i.val)).mulVec (scaled q x) := by
  rw [← Matrix.mulVec_mulVec]
  ext e
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => q i ≠ 0)]
  have t (i : { i // ¬ q i ≠ 0 }) : q i.val = 0 := not_not.mp i.property
  simp [Matrix.diagonal_apply, t, scaled]

variable {M : Matrix E B ℤ} {q : D → ℤ}

theorem Reform.rectangular (a : Reform M (Matrix.diagonal q)) : Rectangular M q := by
  obtain ⟨V,W,X,Y,v,w,x,y⟩ := a
  rw [← y] at x
  let j := Y.submatrix id (fun i : Active q => i.val)
  let r := X.submatrix (fun i : Active q => i.val) id
  have l : r * j = 1 := active_inverse x
  obtain ⟨s,u,t⟩ := complete_split j.mulVecLin r.mulVecLin (fun z => by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, l, Matrix.one_mulVec])
  refine ⟨fromPair V W v w,s,u,?_⟩
  intro z
  change u (M.mulVec (V.mulVec z)) = _
  rw [Matrix.mulVec_mulVec, ← y, active_image]
  exact t _

omit [DecidableEq B] [DecidableEq D] in
theorem Rectangular.shape (a : Rectangular M q) :
    Fintype.card D = Fintype.card B ∧ Fintype.card (Active q) ≤ Fintype.card E := by
  obtain ⟨v,s,u,_⟩ := a
  have e := v.finrank_eq
  have f := u.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at e f
  exact ⟨e, by omega⟩

end SmithLayers.Integral
