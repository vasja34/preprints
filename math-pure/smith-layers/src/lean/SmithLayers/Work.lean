module

public import SmithLayers.Intervals

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {I J L : Type}
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]
open Finset
variable (X Y : Input D J)

def arity (X : Input D J) := Fintype.card X.vars

theorem arities (i : ℕ) :
    arity ((advance p)^[i] X) = arity X + i * Fintype.card J := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← add_assoc,← ih]
    unfold arity advance
    dsimp
    exact Fintype.card_sum

theorem dimensions (i : ℕ) :
    arity ((advance p)^[i] (add X Y)) = arity X + arity Y + i * Fintype.card J ∧
    arity ((advance p)^[i] Y) = arity Y + i * Fintype.card J := by
  rw [arities,arities,arity,add]
  dsimp
  rw [Fintype.card_sum]
  exact ⟨rfl,rfl⟩

/-- A read request contains the actual presentation, including its growing domain. -/
def request (i : ℕ) (upper : Bool) : Input D J :=
  (advance p)^[i] (if upper then add X Y else Y)

def logbook (n : ℕ) : List (Input D J) :=
  (List.range n).flatMap fun i => [request p X Y i true,request p X Y i false]

theorem reads (n : ℕ) : (logbook p X Y n).length = 2*n ∧
    ((logbook p X Y n).flatMap fun _ => List.replicate (Fintype.card J) ()).length =
      2 * Fintype.card J * n := by
  induction n with
  | zero => simp [logbook]
  | succ n ih =>
    unfold logbook at *
    simp only [List.range_succ,List.flatMap_append,List.length_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil,
      List.length_replicate,ih.1,ih.2]
    constructor <;> ring

open Classical in
theorem two_places (j : J) :
    let A := Matrix.fromCols (advance p X).out (disk p J)
    ∀ k, A j k = (if k = Sum.inl (Sum.inr j) then (1 : ℤ) else 0) +
      (if k = Sum.inr j then (p.val : ℤ) else 0) := by
  classical
  intro A k
  rcases k with (i|k)|k
  · simp [A,advance,last]
  · simp [A,advance,last,Matrix.one_apply,eq_comm]
  · change ((p.val : ℤ) • (1 : Matrix J J ℤ)) j k = _
    rw [Matrix.smul_apply,Matrix.one_apply]
    simp [mul_ite,eq_comm]

theorem accumulation (a b : ℕ → ℕ) (m n : ℕ) (e : ∀ i < n, a i ≤ m) :
    (∑ i ∈ range n, (a i - b i)) ≤ n*m ∧
    (∑ i ∈ range n, (a i - b i)).size ≤ (n*m).size := by
  have u : ∑ i ∈ range n, (a i - b i) ≤ n*m := by
    simpa using (sum_le_sum (s := range n) fun i h' =>
      (Nat.sub_le (a i) (b i)).trans (e i (mem_range.mp h')))
  exact ⟨u,Nat.size_le.mpr (u.trans_lt (Nat.size_le.mp le_rfl))⟩

include h in
theorem precision (n : ℕ) (η : ℝ) (a b : ℕ → ℝ)
    (s : ∀ i < n, |a i - (row p (add X Y) i).toReal| ≤ η)
    (t : ∀ i < n, |b i - (row p Y i).toReal| ≤ η) :
    |(∑ i ∈ range n, (a i - b i)) - (record p X Y n).toReal| ≤ 2*n*η := by
  have z (i : ℕ) : row p (add X Y) i ≠ ∞ := dim_finite _ _
  rw [record, ENNReal.toReal_sum (f := due p X Y) (fun i _ => ne_top_of_le_ne_top (z i) tsub_le_self),
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, (η+η) := by
      refine sum_le_sum fun i hi => ?_
      rw [due,ENNReal.toReal_sub_of_le (ordered h p X Y i) (z i),sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add (s i (mem_range.mp hi)) (t i (mem_range.mp hi)))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

end SmithLayers.Observer
