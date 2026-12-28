module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace InternalRanks

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


theorem disjoint_restrict (C D W : L) (w : ℝ)
    (mass : ∀ z : L, z = C ∨ z = D ∨ z = C ⊓ D ∨ z = C ⊔ D →
      val (z ⊓ W) = val z*w) :
    (C ⊓ W) ⊔ (D ⊓ W) = (C ⊔ D) ⊓ W := by
  have sub : (C ⊓ W) ⊔ (D ⊓ W) ≤ (C ⊔ D) ⊓ W :=
    sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  have h := val_sup_add_val_inf (C ⊓ W) (D ⊓ W)
  have e : (C ⊓ W) ⊓ (D ⊓ W) = (C ⊓ D) ⊓ W := by
    simp [inf_left_comm,inf_comm]
  rw [e,mass (C ⊓ D) (by simp),mass C (by simp),mass D (by simp)] at h
  by_contra ne
  have low := strict (lt_of_le_of_ne sub ne)
  rw [mass (C ⊔ D) (by simp)] at low
  linarith [congrArg (fun v : ℝ => v*w) (val_sup_add_val_inf C D)]

theorem cell (B C W : L) (sub : W ≤ C ⊓ B)
    (exactmass : val (B ⊔ C)-val B = val C-val W) : C ⊓ B = W := by
  by_contra ne
  linarith [strict (lt_of_le_of_ne sub (Ne.symm ne)), val_sup_add_val_inf C B, show val (C ⊔ B) = val (B ⊔ C) by rw [sup_comm]]

theorem increment (B C P : L) (sub : P ≤ B ⊓ C) :
    val (B ⊔ C)-val B ≤ val C-val P := by
  linarith [strict.monotone sub,val_sup_add_val_inf B C]

theorem rectangle (c d x y : ℝ) : c*d-(x*d+c*y-x*y) = (c-x)*(d-y) := by ring

theorem all_tight {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (h : ∀ i ∈ s, p i ≤ q i) (sum : ∑ i ∈ s, p i = ∑ i ∈ s, q i)
    (i : ι) (mem : i ∈ s) : p i = q i := by
  apply le_antisymm (h i mem)
  have t := Finset.single_le_sum (f := fun j => q j-p j)
    (fun j hj => sub_nonneg.mpr (h j hj)) mem
  rw [Finset.sum_sub_distrib, sum] at t
  linarith

theorem midpoint (d x y z : ℝ) (le : d^2 ≤ (x^2+y^2)/2-z^2/4)
    (left : x = z/2) (right : y = z/2) : d = 0 := by
  rw [left,right] at le
  nlinarith [sq_nonneg d]

theorem columns (x x' y y' e : ℝ)
    (a : |x-x'| ≤ e) (b : |y-y'| ≤ e) :
    |(x-y)-(x'-y')| ≤ 2*e := by
  obtain ⟨_,_⟩ := abs_le.mp a
  obtain ⟨_,_⟩ := abs_le.mp b
  exact abs_le.mpr ⟨by linarith,by linarith⟩


theorem relative (A B C : L) :
    val (A ⊔ C)-val C ≤ val (A ⊔ B)-val B+(val (B ⊔ C)-val C) := by
  have h := val_sup_add_val_inf (A ⊔ B) (B ⊔ C)
  have e : B ≤ (A ⊔ B) ⊓ (B ⊔ C) := le_inf le_sup_right le_sup_left
  have j : A ⊔ C ≤ (A ⊔ B) ⊔ (B ⊔ C) := sup_le_sup le_sup_left le_sup_right
  linarith [strict.monotone e,strict.monotone j]

theorem sandwich (a b c x y z : ℝ)
    (u : z^2 = a+b-2*c) (v : a+b-2*c ≥ x^2+y^2)
    (t : z ≤ x+y) (nonneg : 0 ≤ z) :
    x^2+y^2 ≤ z^2 ∧ z^2 ≤ 2*(x^2+y^2) := by
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right t nonneg, sq_nonneg (x+y-z),sq_nonneg (x-y),
      mul_le_mul_of_nonneg_right t (show 0 ≤ x+y by linarith)]

end InternalRanks
