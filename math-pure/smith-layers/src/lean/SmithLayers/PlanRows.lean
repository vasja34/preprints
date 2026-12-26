module

public import SmithLayers.Loss

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {I J L : Type}
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]

open FiniteMassSubmoduleSystem
variable {n : ℕ} (U : J → D.q.M.Sub Unit) (v : Matrix J (Fin n) ℤ) (S : ℕ → D.q.M.Sub J)
  (step : ∀ i : Fin n, S (i+1) = S i ⊔ Sub.columnImage (fun j => (v j i : ℚ)) ⊤)

def column (i : Fin n) : Input D J :=
  ⟨J ⊕ Unit,Matrix.fromCols 1 (Matrix.of fun j _ => v j i),
    (S i).directSum (⊤ : D.q.M.Sub Unit)⟩

def byRows : ℝ≥0∞ := ∑' q : Nat.Primes, ENNReal.ofReal (Real.log q.val) *
  ∑ i : Fin n, ∑' k, (dim D.q.M (S (i+1)) - row q (column v S i) k)

def feasible (w : Matrix J (Fin n) ℝ) (z : ℝ≥0∞) : Prop :=
  Transport v (fun j => rank (M := D.q.M) (U j))
    (fun i => rank (M := D.q.M) (S (i+1)) - rank (M := D.q.M) (S i)) w ∧
    z ≤ ENNReal.ofReal (entropyCost v (fun j => rank (M := D.q.M) (U j)) w)

include h

theorem column_image (i : Fin n) :
    value p (column v S i) = D.sp p (S i) ⊔ Sub.columnImage (fun j => v j i) (D.T p).o := by
  unfold value column
  dsimp
  rw [(h.places p).direct,Measure.map_sum,Sub.matrix_eq_s,sp_top h,Sub.n_identity]
  rfl

include step

omit h in
theorem column_hull (i : Fin n) : hull (column v S i) = S (i+1) := by
  unfold hull column
  dsimp
  rw [cast_cols,cast_id,Measure.map_sum,Sub.matrix_eq_s,step]
  rfl

theorem substitute (i : Fin n) :
    (D.T p).rel (D.sp p (S (i+1))) (D.sp p (S i) ⊔ Sub.columnImage (fun j => v j i) (D.T p).o)
      = ∑' k, (dim D.q.M (S (i+1)) - row p (column v S i) k) := by
  rw [← column_image h p v S i, ← column_hull v S step i]
  exact total_loss h p (column v S i)

theorem global_substitute : globalCost D.q D.T D.sp v S = byRows v S := by
  unfold globalCost byRows
  exact tsum_congr fun q => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => substitute h q v S step i)

theorem same_plan (w : Matrix J (Fin n) ℝ) :
    feasible U v S w (globalCost D.q D.T D.sp v S) ↔ feasible U v S w (byRows v S) := by
  rw [global_substitute h v S step]

theorem product_by_rows (u : ∀ j, U j ∈ cutsOf D.q) (b : S 0 = BinaryForms.piSubspace U)
    (a : S n = ⊤) : ∃ w, feasible U v S w (byRows v S) := by
  rw [← global_substitute h v S step]
  exact h.product n U v S u b step a


end SmithLayers.Observer
