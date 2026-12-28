module

public import DimensionTables.Layers

@[expose] public section
noncomputable section
namespace DimensionTables

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L ι : Type*} [Fintype ι]

/-- Exact finite expectation after k independent labels. The state can remember
    a join, a meet, or the set of all labels previously drawn. -/
def draws (p : ι → ℝ) (update : ι → L → L) (f : L → ℝ) : ℕ → L → ℝ
  | 0, x => f x
  | k+1, x => ∑ i, p i * draws p update f k (update i x)

theorem geometric_decay {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (step : ι → L → L) (f : L → ℝ) {z : ℝ} (hz : 0 ≤ z)
    (valid : L → Prop) (preserve : ∀ i x, valid x → valid (step i x))
    (bound : ∀ x, valid x → ∑ i, p i * f (step i x) ≤ z * f x)
    (k : ℕ) (x : L) (hx : valid x) : draws p step f k x ≤ z^k * f x := by
  induction k generalizing x with
  | zero => simp [draws]
  | succ k ih =>
    rw [draws]
    calc
      _ ≤ ∑ i, p i * (z^k * f (step i x)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _ (preserve i x hx)) (hp i)
      _ = z^k * ∑ i, p i * f (step i x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ z^k * (z * f x) := mul_le_mul_of_nonneg_left (bound x hx) (pow_nonneg hz _)
      _ = _ := by rw [pow_succ,mul_assoc]

variable [Lattice L] [RealValuedLattice L] {a b : L} {z : ℝ} {A : ι → L} {p : ι → ℝ}

theorem sampled_meet (ab : a ≤ b) (hp : ∀ i, 0 ≤ p i)
    (hz : 0 ≤ z) (ha : optimum (incidence p A) z a) (k : ℕ) :
    draws p (fun i x => layer a b (A i) ⊓ x) (fun x => val x - val a) k b
      ≤ z^k * (val b - val a) := by
  refine geometric_decay hp _ _ hz (fun x => a ≤ x ∧ x ≤ b) ?_ ?_ k b ⟨ab,le_rfl⟩
  · intro i x hx
    exact ⟨le_inf le_sup_left hx.1,inf_le_right.trans hx.2⟩
  · intro x hx
    exact layer_stability ha hx.1 hx.2

theorem join_contraction (ab : a ≤ b) (one : ∑ i, p i = 1)
    (ha : optimum (incidence p A) z a) (hb : optimum (incidence p A) z b)
    (x : L) (ax : a ≤ x) (xb : x ≤ b) :
    ∑ i, p i * (val b - val (layer a b (A i) ⊔ x)) ≤ (1-z) * (val b - val x) := by
  have e : (∑ i, p i * (val b - val (layer a b (A i) ⊔ x))) =
      (∑ i, p i * (val b-val x)) -
      (∑ i, p i * (val (layer a b (A i))-val a)) +
      ∑ i, p i * (val (layer a b (A i) ⊓ x)-val a) := by
    rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←mul_sub,←mul_add]
    congr 1
    linarith [val_sup_add_val_inf (layer a b (A i)) x]
  rw [e,←Finset.sum_mul,one,layer_total ab ha hb]
  linarith [layer_stability ha ax xb]

/-- The unobserved part of a layer after k draws is at most (1-z)^k times
    its original size. The starting state is the bottom of the layer. -/
theorem sampled_join (ab : a ≤ b) (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (hz : z ≤ 1) (ha : optimum (incidence p A) z a)
    (hb : optimum (incidence p A) z b) (k : ℕ) :
    draws p (fun i x => layer a b (A i) ⊔ x) (fun x => val b - val x) k a
      ≤ (1-z)^k * (val b - val a) := by
  refine geometric_decay hp _ _ (sub_nonneg.mpr hz) (fun x => a ≤ x ∧ x ≤ b) ?_ ?_
    k a ⟨le_rfl,ab⟩
  · intro i x hx
    exact ⟨hx.1.trans le_sup_right,sup_le (sup_le ab inf_le_right) hx.2⟩
  · intro x hx
    exact join_contraction ab one ha hb x hx.1 hx.2

omit [Fintype ι] in
/-- Projection estimate before averaging over the set of distinct labels. -/
theorem projection (U : L) (A : ι → L) (s : Finset ι) [OrderBot L] :
    val (s.sup A) ≤ val U + ∑ i ∈ s, (val (A i) - val (A i ⊓ U)) := by
  classical
  have h : val (s.sup A ⊔ U) ≤ val U + ∑ i ∈ s, (val (A i) - val (A i ⊓ U)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert, sup_assoc, Finset.sum_insert hi]
      have l := strict.monotone (inf_le_inf_left (A i) (le_sup_right : U ≤ s.sup A ⊔ U))
      linarith [val_sup_add_val_inf (A i) (s.sup A ⊔ U)]
  exact (strict.monotone le_sup_left).trans h

end DimensionTables
