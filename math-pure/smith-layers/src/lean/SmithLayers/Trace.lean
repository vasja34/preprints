module

public import SmithLayers.Descent

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {I J L : Type}
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]


variable (X Y : Input D J)
include h

omit [DecidableEq J] in
theorem finite (n : ℕ) : amount p X n ≠ ∞ :=
  (cost_finite h p X.out X.mark n).2

omit [DecidableEq J] in
theorem initial : amount p X 0 = 0 := by
  rw [amount,floorAt,Nat.cast_zero,ClosedSubmoduleSystem.s_identity (show (D.T p).o.pow J ∈ (D.T p).C J by rw [← sp_top h]; exact ((h.places p).pure _).1)]
  exact (D.T p).rel_eq_zero_of_le (value_le h p X)

theorem shift (n : ℕ) :
    amount p X (n+1) = measure p X + amount p (advance p X) n := by
  have d := meet_rel (D.T p).toMeasuredSubmoduleSystem (value p X)
    (floorAt D p J 1) (floorAt D p J (n+1))
  have s := scale_floor (I := J) h p 1 n
  rw [Nat.cast_one,Nat.add_comm] at s
  rw [inf_eq_right.mpr (deeper h p (show 1 ≤ n+1 by omega)),← divided h p X,← s,
    ClosedSubmoduleSystem.rel_eq_enn_real _ (value_closed h p _) (floor_closed p _)] at d
  rw [measure,first h]
  unfold amount
  rw [← s]
  exact d

theorem decompose (n : ℕ) : amount p X n = ∑ i ∈ Finset.range n, row p X i := by
  induction n generalizing X with
  | zero => rw [initial h, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [shift h,ih,Finset.sum_range_succ',add_comm]
    simp only [row, Function.iterate_succ_apply,Function.iterate_zero, id_eq]

theorem accumulate (n : ℕ) :
    record p X Y n + amount p Y n = amount p (add X Y) n := by
  simp only [record,due,decompose h,← Finset.sum_add_distrib,
    tsub_add_cancel_of_le (ordered h p X Y _)]

theorem loop (n : ℕ) : record p X Y n =
    (D.T p).rel (value p X ⊔ value p Y ⊔ floorAt D p J n)
      (value p Y ⊔ floorAt D p J n) := by
  apply (ENNReal.add_left_inj (finite h p Y n)).mp
  rw [accumulate h,amount,amount, value_add h]
  exact (cut_rel _ le_sup_right _).symm

theorem cutoff (n : ℕ) : record p X Y n = directed D p n (value p X) (value p Y) := by
  rw [loop h, directed,sup_assoc,(D.T p).rel_identity]

theorem limit : (D.T p).rel (value p X) (value p Y) = ⨆ n, record p X Y n := by
  rw [(D.T p).rel_eq_iSup_rel_sup_scale _ (value_closed h p X) _ (value_closed h p Y)]
  exact iSup_congr fun i => (loop h p X Y i).symm

theorem complete : (D.T p).rel (value p X) (value p Y) = ∑' i, due p X Y i := by
  rw [limit h, ENNReal.tsum_eq_iSup_nat]
  rfl

theorem congr {X' Y' : Input D J} (e : value p X = value p X')
    (f : value p Y = value p Y') (n : ℕ) : record p X Y n = record p X' Y' n := by
  rw [cutoff h,cutoff h,e,f]

end SmithLayers.Observer
