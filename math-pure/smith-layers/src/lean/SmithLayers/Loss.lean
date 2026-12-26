module

public import SmithLayers.Trace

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

def pureInput (S : D.q.M.Sub J) : Input D J := ⟨J,1,S⟩
def hull (X : Input D J) := X.mark.map (intMatrixCast ℚ X.out)
def loss (p : Nat.Primes) (X : Input D J) (i : ℕ) :=
  dim D.q.M (hull X) - row p X i

omit h in
theorem pure_value (S : D.q.M.Sub J) : value p (pureInput S) = D.sp p S := by
  unfold value pureInput
  dsimp
  rw [Sub.matrix_eq_s]

theorem pure_history (S : D.q.M.Sub J) (i : ℕ) :
    value p ((advance p)^[i] (pureInput S)) = D.sp p S := by
  induction i with
  | zero => exact pure_value p S
  | succ i ih =>
    rw [Function.iterate_succ_apply',at_next h,ih,disk,saturated h p _ _
      (Int.natCast_ne_zero.mpr p.property.ne_zero)]

theorem stationary (S : D.q.M.Sub J) (i : ℕ) : row p (pureInput S) i = dim D.q.M S := by
  unfold row measure
  rw [first h]
  change (D.T p).rel (value p _) _ = _
  rw [pure_history h,above h,Nat.cast_one,one_mul]

theorem row_le (i : ℕ) : row p X i ≤ dim D.q.M (hull X) := by
  rw [← stationary h p _ i]
  apply read_le h p
  apply history h p
  rw [pure_value]
  exact (h.places p).image X.out X.mark

theorem absolute_le (i : ℕ) : row p X i ≤ dim D.q.M (⊤ : D.q.M.Sub J) :=
  (row_le h p X i).trans (rel_left _ le_top _)

theorem loss_mono : Antitone (loss p X) :=
  fun _ _ ij => tsub_le_tsub_left (readings_grow h p X ij) _

theorem costs (n : ℕ) : cost D p n X.out X.mark = ∑ i ∈ Finset.range n, loss p X i := by
  apply (ENNReal.add_left_inj (finite h p X n)).mp
  rw [show cost D p n X.out X.mark + amount p X n = (n:ℝ≥0∞) * dim D.q.M (hull X) from
    balance h p X.out X.mark n,decompose h]
  simp only [loss,← Finset.sum_add_distrib,tsub_add_cancel_of_le (row_le h p X _),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem total_loss : full D p X.out X.mark = ∑' i, loss p X i := by
  rw [full_limit h, ENNReal.tsum_eq_iSup_nat]
  exact iSup_congr (costs h p X)

theorem bound_loss (i : ℕ) : (↑(i+1 : ℕ) : ℝ≥0∞) * loss p X i ≤ full D p X.out X.mark := by
  rw [full_limit h]
  apply le_iSup_of_le (i+1)
  rw [costs h p]
  have b := Finset.sum_le_sum (s := Finset.range (i+1)) fun j hj =>
    loss_mono h p X (Nat.le_of_lt_succ (Finset.mem_range.mp hj) : j ≤ i)
  rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b

theorem stopped {i j : ℕ} (a : loss p X i = 0) (b : i ≤ j) : loss p X j = 0 :=
  le_antisymm ((loss_mono h p X b).trans a.le) bot_le

theorem stationary_after {i j : ℕ} (a : row p X i = dim D.q.M (hull X)) (b : i ≤ j) :
    row p X j = dim D.q.M (hull X) :=
  (row_le h p X j).antisymm (a.ge.trans (readings_grow h p X b))

theorem same_rank_stop {i j : ℕ} (e : dim D.q.M (hull (add X Y)) = dim D.q.M (hull Y))
    (a : row p (add X Y) i = dim D.q.M (hull (add X Y))) (b : row p Y i = dim D.q.M (hull Y))
    (ij : i ≤ j) : due p X Y j = 0 := by
  rw [due, stationary_after h p _ a ij, stationary_after h p _ b ij, e,tsub_self]

end SmithLayers.Observer
