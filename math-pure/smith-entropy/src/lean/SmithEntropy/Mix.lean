module

public import SmithEntropy.Padding

@[expose] public section
noncomputable section

/-! A row missing just one component has a full binary entropy surplus, including the input charge. -/

namespace SmithEntropy

open AddSubgroup Function SmithEntropy.Flag Index
variable {I J G : Type} [AddCommGroup G]
variable {R : Type} [DecidableEq R] {n : ℕ}
variable (u w : R → Prop) (v : Matrix R (Fin n) ℤ)
open scoped Classical
open Real

def input (t : ℝ) (j : R) : ℝ :=
  (if u j then t else 0) + (if w j then 1-t else 0)

def rankAt (t : ℝ) (k : ℕ) :=
  t * Module.finrank ℚ (space u v k) + (1-t) * Module.finrank ℚ (space w v k)

def increment (t : ℝ) (i : Fin n) :=
  rankAt u w v t (i.val+1) - rankAt u w v t i.val

def blend (t : ℝ) (P Q : Matrix R (Fin n) ℝ) : Matrix R (Fin n) ℝ :=
  Matrix.of fun j i => t * P j i + (1-t) * Q j i

def bill (d : R → ℝ) (T : Matrix R (Fin n) ℝ) (j : R) :=
  negMulLog (d j) + ∑ i, term (v j i) (T j i)

theorem scaled_term (t p : ℝ) (x : ℤ) :
    term x (t*p) = t * term x p + p * negMulLog t := by
  rw [term,term,negMulLog_mul]; ring

theorem concave_term (x : ℤ) {t p q : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    t * term x p + (1-t) * term x q ≤ term x (t*p + (1-t)*q) := by
  have z := concaveOn_negMulLog.2 (show p ∈ Set.Ici (0:ℝ) from hp)
    (show q ∈ Set.Ici (0:ℝ) from hq) ht.1 (sub_nonneg.mpr ht.2) (show t + (1-t) = 1 by ring)
  simp only [smul_eq_mul] at z
  unfold term
  linarith

variable [Fintype R]

def BudgetPlan (d : R → ℝ) (e : Fin n → ℝ) (T : Matrix R (Fin n) ℝ) : Prop :=
  (∀ j i, 0 ≤ T j i) ∧ (∀ j i, v j i = 0 → T j i = 0) ∧
  (∀ j, ∑ i, T j i = 1 - d j) ∧ ∀ i, ∑ j, T j i = e i

def price (d : R → ℝ) (T : Matrix R (Fin n) ℝ) := ∑ j, bill v d T j

theorem upgrade (t : ℝ) (i : Fin n) :
    increment u w v t i = t * (if active u v i then 1 else 0) +
      (1-t) * (if active w v i then 1 else 0) := by
  rw [increment,rankAt,rankAt,gain,gain]
  push_cast
  ring

variable {u w v} {t : ℝ} (p : Order u v) (q : Order w v)

theorem blended_plan (h : Full u w v) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    BudgetPlan v (input u w t) (increment u w v t) (blend t p.plan q.plan) := by
  refine ⟨fun j i => add_nonneg (mul_nonneg ht.1 (p.nonnegative j i))
      (mul_nonneg (sub_nonneg.mpr ht.2) (q.nonnegative j i)),?_,?_,?_⟩
  · intro j i e; simp [blend,p.possible j i e,q.possible j i e]
  · intro j
    simp only [blend,Matrix.of_apply,Finset.sum_add_distrib,← Finset.mul_sum,p.row h.1,q.row h.2]
    by_cases a : u j <;> by_cases b : w j <;> simp [input,a,b]
  · intro i
    simp only [blend,Matrix.of_apply,Finset.sum_add_distrib,← Finset.mul_sum,p.gain_column h.1,
      q.gain_column h.2,upgrade]

theorem silent {j : R} (h : complete u v) (hj : u j) (i : Fin n) :
    p.plan j i = 0 := by
  have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => p.plan j i)
    (fun k _ => p.nonnegative _ _) (Finset.mem_univ i)
  rw [p.row h,ite_eq_left hj] at le
  exact le.antisymm (p.nonnegative _ _)

def single (u w : R → Prop) (j : R) := (u j ∧ ¬w j) ∨ (w j ∧ ¬u j)

theorem surplus (h : Full u w v) (ht : t ∈ Set.Icc (0:ℝ) 1) (j : R) :
    t * (∑ i, term (v j i) (p.plan j i)) +
    (1-t) * (∑ i, term (v j i) (q.plan j i)) +
    (if single u w j then binEntropy t else 0) ≤
      bill v (input u w t) (blend t p.plan q.plan) j := by
  by_cases a : u j <;> by_cases b : w j
  · simp [single,a,b,bill,input,blend,silent p h.1 a,silent q h.2 b]
  · simp only [single,a,b,bill,input,blend,Matrix.of_apply,silent p h.1 a]
    simp [binEntropy_eq_negMulLog_add_negMulLog_one_sub,scaled_term,Finset.sum_add_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,q.row h.2,b]
    linarith
  · simp only [single,a,b,bill,input,blend,Matrix.of_apply,silent q h.2 b]
    simp [binEntropy_eq_negMulLog_add_negMulLog_one_sub,scaled_term,Finset.sum_add_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,p.row h.1,a]
    linarith
  · simp [single,a,b,bill,input,blend,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => concave_term _ ht (p.nonnegative _ i) (q.nonnegative _ i)

end SmithEntropy
