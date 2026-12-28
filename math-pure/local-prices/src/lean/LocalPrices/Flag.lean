module

public import LocalPrices.Rank

@[expose] public section
noncomputable section
namespace LocalPrices

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

variable {ι : Type*}

def mass (s : Finset ι) (A : ι → L) (p : ι → ℝ) (U : L) :=
  ∑ i ∈ s, p i * val (U ⊓ A i)

theorem mass_super (s : Finset ι) (A : ι → L) (p : ι → ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ p i) (U W : L) :
    mass s A p U + mass s A p W ≤ mass s A p (U ⊔ W) + mass s A p (U ⊓ W) := by
  unfold mass
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => by
    rw [←mul_add,←mul_add]
    exact mul_le_mul_of_nonneg_left (intersect_super U W (A i)) (nonneg i hi)

def best (f : L → ℝ) (t : ℝ) (U : L) :=
  ∀ W, f W - t * val W ≤ f U - t * val U

/-- All optimizers at distinct prices are nested, without assuming a selected chain. -/
theorem nested (f : L → ℝ)
    (super : ∀ U W, f U + f W ≤ f (U ⊔ W) + f (U ⊓ W))
    (s t : ℝ) (gap : s < t) (U W : L) (a : best f s U) (b : best f t W) :
    W ≤ U := by
  have h : 0 ≤ (s-t)*(val W-val (U ⊓ W)) := by
    linarith [a (U ⊔ W),b (U ⊓ W),super U W,
      congrArg (fun x : ℝ => s*x) (val_sup_add_val_inf U W)]
  by_contra hn
  have lt : U ⊓ W < W := lt_of_le_of_ne inf_le_right (fun he =>
    hn (he ▸ (inf_le_left : U ⊓ W ≤ U)))
  exact (not_lt.mpr h) (mul_neg_of_neg_of_pos (sub_neg.mpr gap)
    (sub_pos.mpr (strict lt)))

theorem optimize_chain (s : Finset ι) (A : ι → L) (p : ι → ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ p i) (t u : ℝ) (gap : t < u)
    (U W : L) (a : best (mass s A p) t U) (b : best (mass s A p) u W) :
    W ≤ U :=
  nested _ (mass_super s A p nonneg) _ _ gap _ _ a b

theorem tied (f : L → ℝ) (t : ℝ)
    (super : ∀ U W, f U + f W ≤ f (U ⊔ W) + f (U ⊓ W))
    (U W : L) (a : best f t U) (b : best f t W) :
    best f t (U ⊔ W) ∧ best f t (U ⊓ W) := by
  have v := congrArg (fun x : ℝ => t*x) (val_sup_add_val_inf U W)
  constructor <;> intro Y <;>
    linarith [a Y,b Y,a (U ⊔ W),b (U ⊓ W),super U W]

theorem gain (s : Finset ι) (A : ι → L) (p : ι → ℝ) (U W : L)
    (nonneg : ∀ i ∈ s, 0 ≤ p i) (unit : ∑ i ∈ s, p i = 1) (le : U ≤ W) :
    0 ≤ mass s A p W - mass s A p U ∧
    mass s A p W - mass s A p U ≤ val W - val U := by
  unfold mass
  constructor
  · exact sub_nonneg.mpr (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (strict.monotone (inf_le_inf_right _ le)) (nonneg i hi))
  · have h : ∀ i ∈ s, p i * val (W ⊓ A i) - p i * val (U ⊓ A i) ≤
        p i * (val W - val U) := by
      intro i hi
      rw [←mul_sub]
      apply mul_le_mul_of_nonneg_left _ (nonneg i hi)
      linarith [strict.monotone (sup_le_sup_right le (A i)),val_sup_add_val_inf U (A i),
          val_sup_add_val_inf W (A i)]
    have k := Finset.sum_le_sum h
    rwa [Finset.sum_sub_distrib, ←Finset.sum_mul, unit, one_mul] at k

end LocalPrices
