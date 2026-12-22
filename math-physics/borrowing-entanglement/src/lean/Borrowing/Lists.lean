module

public import Borrowing.Ordered
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! The finite experiment on a closed simplex. -/
noncomputable section
namespace Borrowing
open Finset Real

/-- Nonnegative amplitudes with Euclidean norm one. Slots of value zero are allowed. -/
def Catalyst (n : ℕ) := {w : Fin n → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, (w i)^2 = 1}

/-- Probabilities, including every face of the simplex. -/
def Spectrum (m : ℕ) := {p : Fin m → ℝ // (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

variable {m n : ℕ}

instance : CoeFun (Catalyst n) (fun _ => Fin n → ℝ) := ⟨Subtype.val⟩
instance : CoeFun (Spectrum m) (fun _ => Fin m → ℝ) := ⟨Subtype.val⟩

theorem Catalyst.nonneg (w : Catalyst n) (i) : 0 ≤ w i := w.property.1 i
theorem Catalyst.unit (w : Catalyst n) : ∑ i, (w i)^2 = 1 := w.property.2
theorem Spectrum.nonneg (p : Spectrum m) (j) : 0 ≤ p j := p.property.1 j
theorem Spectrum.unit (p : Spectrum m) : ∑ j, p j = 1 := p.property.2

theorem Catalyst.le_one (w : Catalyst n) (i) : w i ≤ 1 := by
  have h := single_le_sum (f := fun i => w i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [w.unit] at h
  nlinarith

theorem Spectrum.le_one (p : Spectrum m) (j) : p j ≤ 1 :=
  (single_le_sum (f := fun j => p j) (fun i _ => p.nonneg i) (mem_univ j)).trans_eq p.unit

/-- One nonzero probability. The particular position of the one is irrelevant. -/
def purePair (m : ℕ) [NeZero m] : Spectrum m :=
  ⟨fun j => if j = 0 then 1 else 0, by intro j; simp only; split <;> norm_num, by simp⟩

/-- Entropy in nats. The real logarithm in Lean is zero at zero. -/
def entropy (p : Spectrum m) := ∑ j, p j * (-log (p j))

theorem entropy_nonneg (p : Spectrum m) : 0 ≤ entropy p :=
  sum_nonneg fun j _ => mul_nonneg (p.nonneg j)
    (neg_nonneg.mpr (Real.log_nonpos (p.nonneg j) (p.le_one j)))

theorem pure_entropy [NeZero m] : entropy (purePair m) = 0 := by
  apply sum_eq_zero
  intro i _
  change (if i = (0 : Fin m) then (1 : ℝ) else 0) * -log (if i = 0 then 1 else 0) = 0
  split <;> simp

/-- Product before matching, in lexicographic order. -/
def product (w : Catalyst n) (p : Spectrum m) (l : Fin (n*m)) : ℝ :=
  w (finProdFinEquiv.symm l).1 * √(p (finProdFinEquiv.symm l).2)

/-- Amplitudes in nonincreasing order. -/
def sorted (f : Fin n → ℝ) := f ∘ Tuple.sortDesc f

def branch (w : Catalyst n) (p : Spectrum m) := sorted (product w p)

/-- Unsquared overlap. -/
def overlap (w : Catalyst n) (r p : Spectrum m) : ℝ :=
  ∑ i, branch w r i * branch w p i

def cost (w : Catalyst n) (r p : Spectrum m) : ℝ :=
  √(∑ i, (branch w r i - branch w p i)^2)

def best (n : ℕ) (r p : Spectrum m) := ⨅ w : Catalyst n, cost w r p

theorem sum_sorted (f : Fin n → ℝ) (g : ℝ → ℝ) :
    ∑ i, g (sorted f i) = ∑ i, g (f i) :=
  Equiv.sum_comp (Tuple.sortDesc f) (g ∘ f)

/-- Sum over the product labels, including labels with zero value. -/
theorem sum_branch (w : Catalyst n) (p : Spectrum m) (g : ℝ → ℝ) :
    ∑ i, g (branch w p i) = ∑ i, ∑ j, g (w i * √(p j)) := by
  unfold branch
  rw [sum_sorted, ← Equiv.sum_comp finProdFinEquiv (fun l => g (product w p l)),
    Fintype.sum_prod_type]
  simp [product]

theorem product_nonneg (w : Catalyst n) (p : Spectrum m) (i) : 0 ≤ product w p i :=
  mul_nonneg (w.nonneg _) (sqrt_nonneg _)

theorem branch_nonneg (w : Catalyst n) (p : Spectrum m) (i) : 0 ≤ branch w p i :=
  product_nonneg w p _

theorem branch_ordered (w : Catalyst n) (p : Spectrum m) : Antitone (branch w p) :=
  Tuple.antitone_sortDesc _

theorem branch_unit (w : Catalyst n) (p : Spectrum m) :
    ∑ i, (branch w p i)^2 = 1 := by
  rw [sum_branch w p (fun x => x^2)]
  simp_rw [mul_pow, Real.sq_sqrt (p.nonneg _), ← mul_sum, p.unit, mul_one, w.unit]

theorem branch_mass (w : Catalyst n) (p : Spectrum m) :
    ∑ i, branch w p i = (∑ i, w i) * ∑ j, √(p j) := by
  rw [sum_branch w p (fun x => x)]
  simp only [ ← mul_sum, ← sum_mul]

theorem squared_cost (w : Catalyst n) (r p : Spectrum m) :
    cost w r p ^ 2 = ∑ i, (branch w r i - branch w p i)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem cost_nonneg (w : Catalyst n) (r p : Spectrum m) : 0 ≤ cost w r p :=
  sqrt_nonneg _

theorem cost_self (w : Catalyst n) (p : Spectrum m) : cost w p p = 0 := by
  simp [cost]

/-- Polarization with the global, unsquared overlap. -/
theorem overlap_cost (w : Catalyst n) (r p : Spectrum m) :
    2 * (1 - overlap w r p) = cost w r p ^ 2 := by
  rw [squared_cost]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, branch_unit]
  unfold overlap
  ring

theorem overlap_nonneg (w : Catalyst n) (r p : Spectrum m) : 0 ≤ overlap w r p :=
  sum_nonneg fun _ _ => mul_nonneg (branch_nonneg _ _ _) (branch_nonneg _ _ _)

theorem overlap_le_one (w : Catalyst n) (r p : Spectrum m) : overlap w r p ≤ 1 := by
  linarith [overlap_cost w r p, sq_nonneg (cost w r p)]

theorem best_le (w : Catalyst n) (r p : Spectrum m) : best n r p ≤ cost w r p :=
  ciInf_le ⟨0, by rintro _ ⟨v,rfl⟩; exact cost_nonneg v _ _⟩ w

theorem cost_symm (w : Catalyst n) (r p : Spectrum m) : cost w r p = cost w p r := by
  simp only [cost, sub_sq]
  congr 1
  apply sum_congr rfl
  intros
  ring

end Borrowing
