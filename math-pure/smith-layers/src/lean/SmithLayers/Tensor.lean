module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import SmithLayers.Classification
public import SmithLayers.SmithLengths

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

/-! Based tensor powers. A matrix family has one 2 by 2 factor per
position. The coordinates of a pure tensor are products, so composition
requires summation over all words, including the empty word. -/

abbrev Word (ι : Type) := ι → Bool
abbrev Plane := Matrix Bool Bool ℤ
abbrev Frame (ι : Type) := ι → Plane

variable {ι B D : Type} [Fintype ι] [DecidableEq ι]

def power (u : Frame ι) : Matrix (Word ι) (Word ι) ℤ :=
  Matrix.of fun x y => ∏ i, u i (x i) (y i)

omit [DecidableEq ι] in
theorem power_one : power (fun _ : ι => 1) = 1 := by
  ext x y
  simp [power,Matrix.one_apply,Fintype.prod_boole,funext_iff]

theorem power_mul (u v : Frame ι) :
    power u * power v = power (fun i => u i * v i) := by
  ext x z
  simp only [Matrix.mul_apply,power, Matrix.of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ => Bool)
    (fun i b => u i (x i) b * v i b (z i))).symm

theorem power_left {u v : Frame ι} (s : ∀ i, v i * u i = 1) :
    power v * power u = 1 := by
  rw [power_mul]
  simp_rw [s]
  exact power_one

def slice (u : Frame ι) (L : B → Word ι) : Matrix (Word ι) B ℤ :=
  (power u).submatrix id L

theorem mul_slice (u v : Frame ι) (L : B → Word ι) :
    power u * slice v L = slice (fun i => u i * v i) L := by
  rw [slice,slice,← power_mul,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

theorem slice_left {u v : Frame ι} (s : ∀ i, v i * u i = 1)
    [Fintype B] [DecidableEq B] {L : B → Word ι} (inj : Function.Injective L) :
    Retracts (slice u L) := by
  refine ⟨(power v).submatrix L id,?_⟩
  rw [slice,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, power_left s]
  ext i j
  simp [Matrix.one_apply,inj.eq_iff]

def Down (L : B → Word ι) : Prop :=
  ∀ (b : B) (x : Word ι), x ≤ L b → x ∈ Set.range L

def Upper (u : Frame ι) : Prop := ∀ i, u i true false = 0

omit [DecidableEq ι] in
theorem support {u : Frame ι} (h : Upper u) {x y : Word ι} (e : power u x y ≠ 0) :
    x ≤ y := by
  intro i
  have nz : u i (x i) (y i) ≠ 0 := fun z => e (prod_eq_zero (mem_univ i) z)
  cases a : x i <;> cases b : y i <;> simp_all [Upper]

variable [Fintype B] [DecidableEq B] {L : B → Word ι}
  {u v : Frame ι}

omit [DecidableEq B] in
theorem preserve (inj : Function.Injective L) (d : Down L) (h : Upper u) (v : Frame ι) :
    slice (fun i => v i * u i) L = slice v L * (power u).submatrix L L := by
  rw [← mul_slice]
  ext x b
  simp only [Matrix.mul_apply, slice, Matrix.submatrix_apply, id_eq]
  symm
  refine Fintype.sum_of_injective L inj _ _ (fun y e => ?_) (fun j => rfl)
  have z : power u y (L b) = 0 := by
    by_contra a
    exact e (d b y (support h a))
  rw [z,mul_zero]


omit [DecidableEq ι] [DecidableEq B] in
theorem contained {E D : Type} [Fintype D] {M : Matrix E B ℤ} {N : Matrix E D ℤ}
    {X : Matrix D B ℤ} (e : M = N * X) : columns M ≤ columns N := by
  rintro _ ⟨x,rfl⟩
  exact ⟨X.mulVec x, by rw [e]; exact Matrix.mulVec_mulVec x N X⟩

omit [DecidableEq B] in
theorem complement (inj : Function.Injective L) (d : Down L)
    (h : Upper u) (k : Upper v) (s : ∀ i, u i * v i = 1) (z : Frame ι) :
    columns (slice (fun i => z i * u i) L) = columns (slice z L) := by
  apply le_antisymm (contained (preserve inj d h z))
  have a := preserve inj d k (fun i => z i * u i)
  simp only [Matrix.mul_assoc,s, Matrix.mul_one] at a
  exact contained a

/-- Any two integral frames with first columns agreeing up to signs
give the same cut. Inverses are written on the left. -/
def sameLine (u v : Frame ι) : Prop :=
  ∀ i, ∃ a : ℤ, ∀ x, v i x false = a * u i x false

omit [DecidableEq B] in
theorem change_line (inj : Function.Injective L) (d : Down L) {u' v' : Frame ι}
    (a : ∀ i, u' i * u i = 1) (b : ∀ i, v' i * v i = 1)
    (e : sameLine u v) (f : sameLine v u) :
    columns (slice u L) = columns (slice v L) := by
  have step : ∀ (z t w : Frame ι), (∀ i, t i * z i = 1) → sameLine z w →
      columns (slice w L) ≤ columns (slice z L) := by
    intro z t w p q
    have up : Upper (fun i => t i * w i) := by
      intro i
      obtain ⟨r,h⟩ := q i
      have zz : (t i * z i) true false = 0 := by simp [p]
      simp only [Matrix.mul_apply] at zz ⊢
      simp_rw [h,mul_left_comm (t i _ _) r,← Finset.mul_sum,zz,mul_zero]
    have g := preserve inj d up z
    have b' (i) := mul_eq_one_comm.mp (p i)
    simp only [← Matrix.mul_assoc,b',Matrix.one_mul] at g
    exact contained g
  exact le_antisymm (step v v' u b f) (step u u' v a e)



abbrev Space (ι : Type) := PiTensorProduct ℤ (fun _ : ι => Bool → ℤ)

def words (ι : Type) [Fintype ι] : Module.Basis (Word ι) ℤ (Space ι) :=
  Basis.piTensorProduct (fun _ : ι => Pi.basisFun ℤ Bool)

def pure (u : Frame ι) (j : Word ι) : Space ι :=
  PiTensorProduct.tprod ℤ (fun i b => u i b (j i))

omit [DecidableEq ι] in
theorem tensor_coordinates (u : Frame ι) (j : Word ι) :
    (words ι).equivFun (pure u j) = (power u).col j := by
  funext x
  simp [words,Module.Basis.equivFun_apply,pure,power,Matrix.col_apply]

omit [DecidableEq ι] [DecidableEq B] in
theorem cut_span (u : Frame ι) (L : B → Word ι) :
    (Submodule.span ℤ (Set.range fun b => pure u (L b))).map (words ι).equivFun.toLinearMap =
      (slice u L).mulVecLin.range := by
  rw [Submodule.map_span,← Set.range_comp]
  simp only [Function.comp_def,LinearEquiv.coe_toLinearMap,tensor_coordinates]
  exact (Matrix.range_mulVecLin _).symm


end SmithLayers.Tensor
